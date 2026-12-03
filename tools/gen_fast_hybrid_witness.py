"""Stream a two-root exporter witness into independently checkable Lean blocks."""
import argparse
import json
import re
from collections import defaultdict
from pathlib import Path

WORK = Path(__file__).resolve().parent
BASE = WORK.parent
LEAN = BASE / "lean"
OPENINGS = {"14": ("B",".",".","W",".","."), "22": (".","BW",".",".",".","."),
            "34": (".",".","B","W",".",".")}
PRELUDE = "open PairLeaf180.AllEven\nopen PairLeaf180.AllEven.FastHybridWitness\nset_option maxRecDepth 48000\nset_option maxHeartbeats 0\n"

def read_witness(path, roots, footer):
    state, edges, total = None, [], 0
    with path.open(encoding="utf8") as source:
        for line in source:
            v = line.split()
            if not v:
                continue
            if v[0]=="PROOF_ROOT":
                roots.append((v[1],int(v[2])))
            elif v[0]=="PROOF_STATE":
                if state is not None:
                    yield state,edges
                if int(v[1])!=total or len(v) not in (12,13):
                    raise ValueError("expected consecutively numbered PROOF_STATE records")
                total += 1
                state,edges = v,[]
            elif v[0]=="PROOF_EDGE":
                if state is None or v[1]!=state[1] or len(v)!=9:
                    raise ValueError("edge out of its state group")
                edges.append(v)
            elif v[0]=="PROOF_N":
                footer.append(int(v[1]))
    if state is not None:
        yield state,edges
    if footer!=[total] or not total or not roots:
        raise ValueError("invalid witness root/count")

def rep(h,cols):
    words=[int(h)]
    for col in cols:
        s="" if col=="." else col
        if len(s)>int(h) or set(s)-{"B","W"}:
            raise ValueError("invalid column")
        words.append((1<<len(s)) + sum(1<<i for i,ch in enumerate(s) if ch=="B"))
    return words

def table_index(path, needed):
    counts=defaultdict(int)
    matches={}
    with path.open(encoding="utf8") as src:
        for line in src:
            v=line.split()
            if not v or v[0] not in ("TW","TB"):
                continue
            h,cols=int(v[1]),tuple(v[2:8])
            white=v[0]=="TW"
            kind=v[8]
            i=counts[kind]
            counts[kind]+=1
            for m,oriented in enumerate((cols,cols[::-1])):
                key=white,h,oriented
                if key in needed:
                    matches.setdefault(key,(kind,i,m,cols))
    if needed!=matches.keys():
        raise ValueError(f"missing rows in {path.name}: {needed-matches.keys()}")
    return {k:(i+(counts["LEAF"] if kind=="NODE" else 0),m,cols)
            for k,(kind,i,m,cols) in matches.items()}

def numbers(wit):
    return [] if wit=="-" else list(map(int,wit.split(",")))

def pack_edge(v):
    _,_,_,mv,vr,dst,kind,mir,wit=v
    if kind in ("RAW_C","MUCOL"):
        marks=[] if wit=="-" else [numbers(a) for a in wit.split(";")]
        cuts=[]
        if any(len(a)!=6 for a in marks):
            raise ValueError("bad rank")
    elif kind in ("RAW_G","MUG","CTOG"):
        marks,cuts=[],numbers(wit)
    else:
        raise ValueError(f"unknown edge {kind}")
    return [int(mv)-1,int(vr),int(dst),int(mir),len(marks),
            *(n for a in marks for n in a),len(cuts),*cuts]

def pack_state(v,edges,table_ids,lookup,ext):
    c,w=int(v[2]=="C"),int(v[3]=="W")
    h,cols=int(v[4]),tuple(v[5:11])
    kind=v[11]
    if kind=="WHITE_FOUR":
        data=[0]
    elif kind=="PAIR_LEAF":
        data=[1]
    elif kind=="SW_TABLE_CERT":
        t=v[12]
        row,mir,_=lookup[t][bool(w),h,cols]
        data=[2,table_ids[t],row,mir]
    elif kind=="CERTIFIED_LOCAL_W":
        row,mir=ext[bool(w),h,cols]
        data=[3,row,mir]
    elif kind=="NODE":
        if len(edges)==1 and edges[0][6]=="CAST_CTOG":
            e=edges[0]
            cuts=numbers(e[8])
            data=[4,int(e[5]),int(e[7]),len(cuts),*cuts]
        else:
            ordered=sorted(edges,key=lambda e:(int(e[3]),int(e[4])))
            if not ordered:
                raise ValueError("empty node")
            data=[5,int(ordered[0][2])-1] if w else [6]
            data.extend([len(ordered),*(n for e in ordered for n in pack_edge(e))])
    else:
        raise ValueError(f"unknown state end {kind}")
    if kind!="NODE" and edges:
        raise ValueError("terminal with outgoing edges")
    return " ".join(map(str,[*rep(h,cols),c,w,*data]))

def balanced(items, combine):
    if len(items)==1:
        return items[0]
    mid=len(items)//2
    return combine(balanced(items[:mid],combine),balanced(items[mid:],combine))

def generate(witness, tag, table_dir, ext_path, out, block, shard, data_per_file):
    pkg=f"Generated.Witness{tag}"
    ns="PairLeaf180.AllEven."+pkg
    roots,footer=[],[]
    wanted=defaultdict(set)
    ext_used=False
    root_id=None
    for v,_ in read_witness(witness,roots,footer):
        if v[2:5]==["G","B","8"] and tuple(v[5:11])==OPENINGS[tag]:
            if any(int(v[1])==i for _,i in roots):
                root_id=int(v[1])
        if v[11]=="SW_TABLE_CERT":
            wanted[v[12]].add((v[3]=="W",int(v[4]),tuple(v[5:11])))
        if v[11]=="CERTIFIED_LOCAL_W":
            ext_used=True
    if root_id is None:
        raise ValueError(f"missing canonical G opening root {tag}")
    ext={}
    for i,line in enumerate(ln for ln in ext_path.read_text().splitlines() if ln and not ln.startswith("#")):
        side,h,*cols=line.split()
        for m,cs in enumerate((tuple(cols),tuple(cols[::-1]))):
            ext.setdefault((side=="W",int(h),cs),(i,m))
    n=footer[0]
    names=sorted(wanted)
    ids={name:i for i,name in enumerate(names)}
    idx={t:table_index(table_dir/t,wanted[t]) for t in names}
    dest=out/"Generated"/f"Witness{tag}"
    dest.mkdir(parents=True,exist_ok=True)
    mods=[]
    def write(mod, imports, body):
        src="\n".join("import "+m for m in imports)+f"\nnamespace {ns}\n"+PRELUDE+"\n".join(body)+f"\nend {ns}\n"
        src=re.sub(r"(?m)^def ", "noncomputable def ", src)
        (dest/(mod+".lean")).write_text(src,encoding="utf8",newline="\n")
        mods.append(mod)
    def literal(rows):
        return json.dumps("\n".join(rows),ensure_ascii=False)
    raw_chunks=[]
    file_chunks=[]
    big=n>data_per_file
    current=[]
    def flush_rows():
        if not current: return
        ci=len(raw_chunks)
        key=f"rows{ci}"
        file_chunks.append(f"fast_nodes {key} from {literal(current)}")
        raw_chunks.append(key)
        current.clear()
    for v,es in read_witness(witness,[],[]):
        current.append(pack_state(v,es,ids,idx,ext))
        last=int(v[1])+1
        if len(current)>=512 or last%data_per_file==0 or last==n:
            flush_rows()
        if big and (last%data_per_file==0 or last==n):
            write(f"Rows{(last-1)//data_per_file}",["FastHybridWitness"],file_chunks)
            file_chunks=[]
    body=list(file_chunks)
    for i,name in enumerate(names):
        refs={}
        for (white,h,_),(j,_,cols) in idx[name].items():
            refs[2*j+white]=[int(white),j,*rep(h,cols)]
        entries=[" ".join(map(str,refs[k])) for k in sorted(refs)]
        body.append(f"fast_refs refs{i} from {literal(entries)}")
    tree=balanced(raw_chunks,lambda a,b:f"(.fork {a} {b})")
    views=", ".join("refs"+str(i) for i in range(len(names)))
    ext_data="provedPureAirExtCerts" if ext_used else "#[]"
    body.extend([f"def nodes : RowTree HybridNode {n} := {tree}",
                 f"def views : Array RefTree := #[{views}]",
                 f"def base : IndexedHybridFile := ⟨{n},nodes,#[],{ext_data}⟩",
                 "def file (ts : Array TableFile) : IndexedHybridFile := {base with tables := ts}",
                 f"def rootNode := (nodes.lookup {root_id}).get (by decide +kernel)"])
    imports=["FastHybridWitness"]+(["PureAirCerts"] if ext_used else [])
    write("Data",imports+[pkg+"."+m for m in mods if m.startswith("Rows")],body)
    blocks=[]
    def join(a,b):
        pa,la,sa,ea=a
        pb,lb,sb,eb=b
        ln=f"lengths_{sa}_{eb}"
        ok=f"ok_{sa}_{eb}"
        body.extend([f"def {ln} := {la} ++ {lb}",
                     f"theorem {ok} : parts base views {sa} {ln} ∧ {ln}.sum={eb-sa} := parts_join {pa} {pb} (by decide)"])
        return ok,ln,sa,eb
    for start in range(0,n,shard):
        end=min(n,start+shard)
        body=[]
        pieces=[]
        for lo in range(start,end,block):
            size=min(end-lo,block)
            la=f"len_{lo}"
            pa=f"p_{lo}"
            body.extend([f"def {la} : List Nat := [{size}]",
                         f"theorem {pa} : parts base views {lo} {la} ∧ {la}.sum={size} := ⟨⟨by decide +kernel,trivial⟩,rfl⟩"])
            pieces.append((pa,la,lo,lo+size))
        blocks.append(balanced(pieces,join))
        write("B"+str(start),[pkg+".Data"],body)
    body=[]
    p,l,_,_=balanced(blocks,join)
    sound="provedPureAirExtCerts_sound" if ext_used else "extCertsSound_empty"
    body.extend([f"theorem assembled (ts : Array TableFile) (bound : Bound views ts) (tabs : (file ts).tablesChecked=true) : (file ts).check=true :=",
                 f"  FastHybridWitness.checked (f := base) bound (by rw [{p}.2]; decide) {p}.1 tabs",
                 f"theorem win_of_check (ts : Array TableFile) (ok : (file ts).check=true) (m : Nat) (hm : 4 ≤ m) : SW.WWin false (root{tag} (2*m)) := by",
                 f"  have row : (file ts).nodes.lookup {root_id}=some rootNode := rfl",
                 "  have mode : rootNode.isC=false := rfl","  have turn : rootNode.whiteTurn=false := rfl",
                 "  have fit := IndexedHybridFile.nodeFits ok row mode",
                 f"  have board : rootNode.rep.gBoard fit = root{tag}G 8 (by decide) := by",
                 "    apply gBoardToPos_inj",f"    rw [Rep.gBoard_pos,(root{tag}_conversion 8 (by decide)).1]",
                 "    refine SW.Pos.ext rfl (funext fun c => ?_)",
                 "    have cases6 : ∀ k : SW.Col, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by decide",
                 "    rcases cases6 c with rfl | rfl | rfl | rfl | rfl | rfl <;>",
                 "      exact SW.Axis.ext rfl (funext fun r => by rcases r with _ | _ | _ | _ <;> rfl)",
                 "  have clear : IsClearG (rootNode.rep.gBoard fit) 5 := by",
                 f"    rw [board]; exact of_decide_eq_true (by decide +kernel : isClearGBool (root{tag}G 8 (by decide)) 5=true)",
                 "  have above : ∀ c : SW.Col, ((rootNode.rep.gBoard fit).cols c).length ≤ 5 := by",
                 "    rw [board]; decide",
                 "  obtain ⟨d,path,eq⟩ := gCone_pure_air clear above (m-4)",
                 f"  have won := IndexedHybridFile.sound ok {sound} row mode d path",
                 f"  have pos : gBoardToPos d=root{tag} (2*m) := by",
                 f"    rw [eq,board,(root{tag}_conversion 8 (by decide)).1]",
                 "    exact SW.Pos.ext (by change 8+2*(m-4)=2*m; omega) rfl",
                 "  rw [turn,pos] at won; exact won",
                 "#print axioms assembled","#print axioms win_of_check"])
    pivot=next(i for i,s in enumerate(body) if s.startswith("theorem win_of_check"))
    write("Opening",[pkg+".Data","OpeningGlue"],body[pivot:-2]+["#print axioms win_of_check"])
    write("Proof",[pkg+"."+m for m in mods if re.fullmatch(r"B\d+",m)]+[pkg+".Opening"],
          body[:pivot]+["#print axioms assembled"])
    tabns=[]
    timps=[]
    for i,t in enumerate(names):
        name=re.sub(r"[^A-Za-z0-9_]","_",Path(t).stem)
        mod="Generated.SWTables."+name
        lib=LEAN/".lake/build/lib/lean"/Path(*mod.split("."))
        flat=(LEAN/Path(*mod.split("."))).with_suffix(".lean")
        main_src=LEAN/Path(*mod.split("."))/"Main.lean"
        split=main_src.exists()
        has_data=split and (mod+".Data") in main_src.read_text(encoding="utf-8",errors="replace")[:1024]
        tns="PairLeaf180.AllEven."+mod
        tabns.append(tns)
        timps.append(mod+(".Main" if split else ""))
        link_dep=mod+(".Data" if has_data else (".Main" if split else ""))
        write("Link"+str(i),[pkg+".Data",link_dep],
              [f"theorem binding{i} : refs{i}.check (readFile {tns}.win.file)=true := by",
               f"  change refs{i}.check (readFile (IndexedFile.file {tns}.win.rows))=true",
               f"  rw [← readIndexed_eq {tns}.win.rows]; decide +kernel"])
    fns=", ".join(t+".win.file" for t in tabns)
    body=[f"def tables : Array TableFile := #[{fns}]"]
    def cases_fin(theorems):
        if not theorems: return ["  intro ⟨i,hi⟩","  change i < 0 at hi","  omega"]
        return ["  intro ⟨i,hi⟩",f"  change i < {len(theorems)} at hi","  match i,hi with"]+[
            f"  | {i},_ => exact {t}" for i,t in enumerate(theorems)] + [
            f"  | k+{len(theorems)}, h => omega"]
    body+=["theorem bound : Bound views tables := by","  apply boundOf (by rfl)"]+cases_fin(["binding"+str(i) for i in range(len(names))])
    body+=["theorem tables_checked : (file tables).tablesChecked=true := by","  apply IndexedHybridFile.tablesChecked_of"]+cases_fin([t+".win.checked" for t in tabns])
    body+=["theorem checked : (file tables).check=true := assembled tables bound tables_checked",
           f"theorem win (m : Nat) (hm : 4 ≤ m) : SW.WWin false (root{tag} (2*m)) := win_of_check tables checked m hm",
           "#print axioms checked","#print axioms win"]
    write("Main",[pkg+".Proof"]+[pkg+".Link"+str(i) for i in range(len(names))]+timps,body)
    manifest=dict(root=tag,states=n,roots=roots,ext_used=ext_used,tables=names,table_imports=timps,
                  blocks=(n+block-1)//block,shards=len(blocks),package=pkg,modules=mods)
    (dest/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf8")
    return manifest

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--witness",type=Path,required=True)
    p.add_argument("--root-tag",choices=OPENINGS,required=True)
    p.add_argument("--table-dir",type=Path,default=BASE/"tables_all_combined")
    p.add_argument("--cert-ext",type=Path,default=BASE/"receipts/proved_pureair_roots.txt")
    p.add_argument("--output",type=Path,default=LEAN)
    p.add_argument("--block",type=int,default=8)
    p.add_argument("--shard",type=int,default=512)
    p.add_argument("--data-per-file",type=int,default=16384)
    a=p.parse_args()
    if min(a.block,a.shard,a.data_per_file)<1:
        p.error("positive shard sizes and Worker 19 output directory required")
    m=generate(a.witness,a.root_tag,a.table_dir,a.cert_ext,a.output.resolve(),a.block,a.shard,a.data_per_file)
    print(f"{m['package']}: states={m['states']} blocks={m['blocks']} shards={m['shards']} SW={len(m['tables'])}")

