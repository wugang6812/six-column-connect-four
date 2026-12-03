import W10GridLifts

namespace PairLeaf180.W5.UpperGeometry
open SW AllEven MidCut MidCut.Check MidCut2

def alternating (n : Nat) : Axis :=
  ⟨2*n+1, fun y => if y=0 then .floor else if y≤2*n then pairCell false true y else .air⟩

theorem alternating_stack (n) : Stack (alternating n) := by
  refine ⟨by simp [alternating],by simp [alternating],?_,?_⟩
  · intro y hpos hend
    change y < 2*n+1 at hend
    refine ⟨if y%2=1 then false else true,?_⟩
    simp [alternating,pairCell,show y≠0 by omega,show y≤2*n by omega]
  · intro y hend
    change 2*n+1 ≤ y at hend
    simp [alternating,show y≠0 by omega,show ¬ y≤2*n by omega]

theorem copy_eq {s t : Axis} (ss : Stack s) (st : Stack t) (h : Turbo.copyAxis s t = true) :
    s = t := by
  simp only [Turbo.copyAxis,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  apply Axis.ext h.1
  funext y
  by_cases hy : y<s.top
  · exact h.2 y (by omega)
  · rw [ss.air y (by omega),st.air y (by omega)]

theorem insert_alternating (n r k : Nat) (ev : r%2=0) (hr : r≤2*n) :
    imgAxis (alternating n) r false true k = alternating (n+k) := by
  apply Axis.ext
  · change 2*n+1+2*k = 2*(n+k)+1
    omega
  · funext y
    by_cases hz : y=0
    · subst y; simp [imgAxis,alternating]
    by_cases left : y≤r
    · simp [imgAxis,alternating,hz,left,show y≤2*n by omega,show y≤2*(n+k) by omega]
    by_cases mid : y≤r+2*k
    · simp [imgAxis,alternating,hz,left,mid,show y≤2*(n+k) by omega,pairCell,show (y-r)%2=y%2 by omega]
    have nonzero : y-2*k≠0 := by omega
    have cap : y-2*k≤2*n ↔ y≤2*(n+k) := by omega
    simp [imgAxis,alternating,hz,left,mid,nonzero,cap,pairCell,show (y-2*k)%2=y%2 by omega,Nat.mul_add]

theorem insert_twice (s : Axis) (r k l : Nat) (p0 p1 : Bool) :
    imgAxis (imgAxis s r p0 p1 k) r p0 p1 l = imgAxis s r p0 p1 (k+l) := by
  apply Axis.ext
  · change s.top+2*k+2*l=s.top+2*(k+l); omega
  · funext y
    by_cases left : y≤r
    · simp [imgAxis,left]
    by_cases early : y≤r+2*l
    · simp [imgAxis,left,early,show y≤r+2*(k+l) by omega]
    have late : ¬ y-2*l≤r := by omega
    have inside : y-2*l≤r+2*k ↔ y≤r+2*(k+l) := by omega
    have parity : (y-2*l-r)%2=(y-r)%2 := by omega
    have sub : y-2*l-2*k=y-2*(k+l) := by omega
    simp [imgAxis,left,early,late,inside,pairCell,parity,sub,Nat.mul_add,Nat.add_assoc]

def center := [true,false,true,false,true,false,true,true,true,false]
def lowWords (n : Nat) := six [false,false] [] center [false,true]
  (List.replicate (3+n) [false,true]).flatten []
def low (n : Nat) := wordsPos 12 (lowWords n)
def lowCuts (n : Nat) : CutState := six none none (some (2,true,false)) none
  (if n=3 then some (12,false,true) else none) none
def highWords := six [false,false] []
  [true,false,true,false,true,false,true,false,true,false,true,true,true,false]
  [false,true] [false,true,false,true,false,true] []
def high := wordsPos 16 highWords
def highCuts : CutState := six none none (some (2,true,false)) none none none
def static : Static2 := ⟨six none none none none (some (2,false,true)) none, fun _ => none⟩
def entry : Entry := ⟨highWords,highCuts,false,fun _ => none,fun _ => 0⟩
def fill (i : Nat) (c : Col) := if c=4 then i-3 else 0

theorem low_fifth (n : Nat) (hn : n≤3) : (low n).col 4 = alternating (3+n) := by
  apply copy_eq (wordsPos_stack ..) (alternating_stack _)
  match n with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _+4 => omega

theorem high_fifth : high.col 4 = alternating 3 :=
  copy_eq (wordsPos_stack ..) (alternating_stack _) (by decide +kernel)

theorem high_center : high.col 2 = imgAxis ((low 0).col 2) 2 true false 2 :=
  copy_eq (wordsPos_stack ..) (imgAxis_stack (wordsPos_stack ..) (by decide) _ _ _) (by decide +kernel)

theorem fifth (i j : Nat) :
    (img2 static i j high highCuts zeroFill).col 4 =
    (img (2+(i+j)) (low (min i 3)) (lowCuts (min i 3)) (fill i)).col 4 := by
  change imgAxis (high.col 4) 2 false true i =
    imgCol (2+(i+j)) (low (min i 3)) (lowCuts (min i 3)) (fill i) 4
  rw [high_fifth,insert_alternating 3 2 i (by decide) (by decide)]
  by_cases small : i<3
  · rw [Nat.min_eq_left (by omega : i≤3)]
    have c : lowCuts i 4 = none := by
      change (if i=3 then _ else _) = none
      rw [if_neg (by omega)]
    simp only [imgCol,c]
    exact (low_fifth _ (by omega)).symm
  · rw [Nat.min_eq_right (by omega : 3≤i)]
    change alternating (3+i) = imgAxis ((low 3).col 4) 12 false true (i-3)
    rw [low_fifth 3 (by decide),insert_alternating 6 12 (i-3) (by decide) (by decide)]
    congr 1
    omega

theorem image_eq (i j : Nat) :
    img2 static i j high highCuts zeroFill =
    img (2+(i+j)) (low (min i 3)) (lowCuts (min i 3)) (fill i) := by
  apply Pos.ext
  · change 16+2*(i+j)=12+2*(2+(i+j)); omega
  · funext c
    apply Turbo.onSix (P := fun d => (img2 static i j high highCuts zeroFill).col d =
      (img (2+(i+j)) (low (min i 3)) (lowCuts (min i 3)) (fill i)).col d) rfl rfl ?_ rfl (fifth i j) rfl c
    change imgAxis (high.col 2) 2 true false (i+j) =
      imgAxis ((low 0).col 2) 2 true false (2+(i+j))
    rw [high_center,insert_twice]

theorem fill_ok (i j) : FillOK (2+(i+j)) (low (min i 3)) (lowCuts (min i 3)) (fill i) := by
  constructor
  · intro c _
    unfold fill
    split <;> omega
  · intro c none
    by_cases hc : c=4
    · subst c
      by_cases small : i<3
      · simp [fill,show i-3=0 by omega]
      · rw [Nat.min_eq_right (by omega : 3≤i)] at none
        contradiction
    · simp [fill,hc]

theorem coneWin {k : Cert} {J : Nat} (hJ : 1≤J) (ok : certB2 k J=true)
    (rows : ∀ n, n≤3 → k.BN (low n) (lowCuts n)) :
    ∀ q, Cone high q → WWin false q := by
  have root : root2B 16 static entry = true := by decide +kernel
  obtain ⟨a,b,both,below,starts⟩ := root2B_spec root
  apply leaf2_cone_win (wordsPos_stack 16 highWords) both below starts
  intro i j
  change WWin false (img2 static i j high highCuts zeroFill)
  rw [image_eq]
  exact cert_levels2 hJ ok _ _ _ _ (rows _ (Nat.min_le_right ..)) (fill_ok i j)

#print axioms image_eq
#print axioms coneWin
end PairLeaf180.W5.UpperGeometry
