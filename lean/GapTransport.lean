import Std

namespace PairLeaf180.SW

abbrev Col := Fin 6
abbrev Rank := Col → Nat

inductive Cell where
  | floor
  | air
  | stone (white : Bool)
  deriving DecidableEq, Repr

@[ext] structure Axis where
  top : Nat                 -- first empty one-based row
  read : Nat → Cell

@[ext] structure Pos where
  h : Nat
  col : Col → Axis

def rowOne {h : Nat} (i : Fin h) : Nat := i.val + 1

def rowZero {h : Nat} (y : Nat) (low : 0 < y) (high : y ≤ h) :
    Fin h :=
  ⟨y - 1, by omega⟩

theorem zero_one {h : Nat} (i : Fin h) :
    rowZero (rowOne i) (by simp [rowOne])
      (by have := i.isLt; simp [rowOne]; omega) = i := by
  apply Fin.ext
  simp [rowZero, rowOne]

theorem one_zero {h y : Nat} (low : 0 < y) (high : y ≤ h) :
    rowOne (rowZero y low high) = y := by
  change y - 1 + 1 = y
  omega

def up (a m : Nat) : Nat := if m ≤ a then m else m + 2

def down (a y : Nat) : Nat := if y ≤ a then y else y - 2

theorem down_up (a m : Nat) : down a (up a m) = m := by
  unfold up down
  (repeat' split) <;> omega

theorem down_up_prev (a m : Nat) :
    down a (up a m - 1) = m - 1 := by
  unfold up down
  (repeat' split) <;> omega

theorem down_up_two (a m : Nat) :
    down a (up a m - 2) = m - 2 := by
  unfold up down
  (repeat' split) <;> omega

theorem up_lt (a m n : Nat) : up a m < up a n ↔ m < n := by
  unfold up
  (repeat' split) <;> omega

theorem up_le (a m n : Nat) : up a m ≤ up a n ↔ m ≤ n := by
  unfold up
  (repeat' split) <;> omega

def cutAxis (s : Axis) (a : Nat) : Axis :=
  ⟨up a s.top, fun y => s.read (down a y)⟩

def stretch (b : Pos) (k : Rank) : Pos :=
  ⟨b.h + 2, fun c => cutAxis (b.col c) (k c)⟩

def Mark (h : Nat) (f : Nat → Cell) (y : Nat) : Prop :=
  y = h + 1 ∨ y = h + 2 ∨
    (0 < y ∧ y ≤ h ∧ f y ≠ f (y - 2))

def Adj (h : Nat) (f : Nat → Cell) (l u : Nat) : Prop :=
  Mark h f l ∧ Mark h f u ∧ l < u ∧
    ∀ y, l < y → y < u → ¬ Mark h f y

theorem mark_up {h a : Nat} (ha : a ≤ h)
    (f : Nat → Cell) (m : Nat) :
    Mark (h + 2) (fun y => f (down a y)) (up a m) ↔
      Mark h f m := by
  simp only [Mark, down_up, down_up_two]
  by_cases e : f m = f (m - 2) <;>
    simp [e, up] <;> (repeat' split) <;> omega

theorem mark_image {h a : Nat} (ha : a ≤ h)
    (f : Nat → Cell) (y : Nat) :
    Mark (h + 2) (fun z => f (down a z)) y ↔
      ∃ m, Mark h f m ∧ up a m = y := by
  constructor
  · intro hy
    by_cases lo : y ≤ a
    · have e : up a y = y := ite_eq_left lo
      rw [← e] at hy
      exact ⟨y, (mark_up ha f y).mp hy, e⟩
    · by_cases hi : a + 2 < y
      · have e : up a (y - 2) = y := by
          unfold up
          split <;> omega
        rw [← e] at hy
        exact ⟨y - 2, (mark_up ha f (y - 2)).mp hy, e⟩
      · have e : down a y = down a (y - 2) := by
          unfold down
          (repeat' split) <;> omega
        rcases hy with hy | hy | ⟨_, _, hy⟩
        · omega
        · omega
        · exact False.elim (hy (congrArg f e))
  · rintro ⟨m, hm, rfl⟩
    exact (mark_up ha f m).mpr hm

theorem original_of_mark {h a y : Nat} (ha : a ≤ h)
    {f : Nat → Cell}
    (hm : Mark (h + 2) (fun z => f (down a z)) y) :
    up a (down a y) = y := by
  obtain ⟨m, _, rfl⟩ := (mark_image ha f y).mp hm
  rw [down_up]

theorem adj_transport {h a l u : Nat} (ha : a ≤ h)
    (f : Nat → Cell) :
    Adj (h + 2) (fun z => f (down a z)) (up a l) (up a u) ↔
      Adj h f l u := by
  constructor
  · rintro ⟨hl, hu, hlt, hn⟩
    refine ⟨(mark_up ha f l).mp hl, (mark_up ha f u).mp hu,
      (up_lt a l u).mp hlt, ?_⟩
    intro y ly yu hm
    exact hn (up a y) ((up_lt a l y).mpr ly) ((up_lt a y u).mpr yu)
      ((mark_up ha f y).mpr hm)
  · rintro ⟨hl, hu, hlt, hn⟩
    refine ⟨(mark_up ha f l).mpr hl, (mark_up ha f u).mpr hu,
      (up_lt a l u).mpr hlt, ?_⟩
    intro y ly yu hm
    obtain ⟨m, mm, rfl⟩ := (mark_image ha f y).mp hm
    exact hn m ((up_lt a l m).mp ly) ((up_lt a m u).mp yu) mm

theorem endpoint_outside {h l u m : Nat} {f : Nat → Cell}
    (g : Adj h f l u) (hm : Mark h f m) :
    m ≤ l ∨ u ≤ m := by
  by_cases e : m ≤ l
  · exact Or.inl e
  · right
    by_cases v : u ≤ m
    · exact v
    · exact False.elim (g.2.2.2 m (by omega) (by omega) hm)

def Band (h : Nat) (s : Axis) (l u : Nat) : Prop :=
  Adj h s.read l u ∧ 2 ≤ l ∧ u ≤ h + 1 ∧
    ((l < s.top ∧ s.read l ≠ s.read (l - 1)) ∨
      (l = s.top + 1 ∧ u = h + 1))

theorem band_transport {h a : Nat} {s : Axis}
    (a2 : 2 ≤ a) (ah : a ≤ h) (atop : a ≠ s.top)
    (l u : Nat) :
    Band (h + 2) (cutAxis s a) (up a l) (up a u) ↔
      Band h s l u := by
  have h₂ : 2 ≤ up a l ↔ 2 ≤ l := by
    unfold up
    split <;> omega
  have ceiling : up a (h + 1) = h + 2 + 1 := by
    unfold up
    split <;> omega
  have top : up a (s.top + 1) = up a s.top + 1 := by
    unfold up
    (repeat' split) <;> omega
  have inj (v w : Nat) : up a v = up a w ↔ v = w := by
    unfold up
    (repeat' split) <;> omega
  have cap : up a u ≤ h + 2 + 1 ↔ u ≤ h + 1 := by
    rw [← ceiling, up_le]
  have capEq : up a u = h + 2 + 1 ↔ u = h + 1 := by
    rw [← ceiling, inj]
  have airEq : up a l = up a s.top + 1 ↔ l = s.top + 1 := by
    rw [← top, inj]
  simp only [Band, cutAxis, adj_transport ah, h₂, cap, up_lt,
    down_up, down_up_prev, airEq, capEq]

def dist (i j : Col) : Nat := (i.val - j.val) + (j.val - i.val)

def need (i j : Col) : Nat :=
  if i.val = j.val then 4 else dist i j + 1

theorem dist_symm (i j : Col) : dist j i = dist i j := by
  unfold dist
  omega

theorem need_symm (i j : Col) : need j i = need i j := by
  unfold need
  rw [dist_symm i j]
  (repeat' split) <;> omega

structure Bounds (b : Pos) (l u : Rank) : Prop where
  band : ∀ c, Band b.h (b.col c) (l c) (u c)
  sep : ∀ i j, dist i j ≤ 3 → l i + need i j ≤ u j

def Allowed (b : Pos) (k : Rank) : Prop := ∃ u, Bounds b k u

theorem width {b : Pos} {l u : Rank} (p : Bounds b l u) (c : Col) :
    l c + 4 ≤ u c := by
  simpa [need, dist] using p.sep c c (by simp [dist])

def imageRank (x k : Rank) : Rank := fun c => up (x c) (k c)

theorem pair_transport {a A b B l u k : Nat} (positive : 0 < k)
    (ab : a + k ≤ B) (ba : b + k ≤ A)
    (hl : l ≤ a ∨ A ≤ l) (hu : u ≤ b ∨ B ≤ u) :
    up a l + k ≤ up b u ↔ l + k ≤ u := by
  unfold up
  (repeat' split) <;> omega

theorem bounds_transport {b : Pos} {x v : Rank} (px : Bounds b x v)
    (l u : Rank) :
    Bounds (stretch b x) (imageRank x l) (imageRank x u) ↔
      Bounds b l u := by
  have bands (c : Col) :
      Band (stretch b x).h ((stretch b x).col c)
          (imageRank x l c) (imageRank x u c) ↔
        Band b.h (b.col c) (l c) (u c) := by
    obtain ⟨g, two, cap, kind⟩ := px.band c
    have lt := g.2.2.1
    have ne : x c ≠ (b.col c).top := by
      rcases kind with ⟨k, _⟩ | ⟨k, _⟩ <;> omega
    exact band_transport two (by omega) ne _ _
  have pairs (bs : ∀ c, Band b.h (b.col c) (l c) (u c))
      (i j : Col) (d : dist i j ≤ 3) :
      imageRank x l i + need i j ≤ imageRank x u j ↔
        l i + need i j ≤ u j := by
    have rev := px.sep j i (by simpa only [dist_symm i j] using d)
    rw [need_symm i j] at rev
    exact pair_transport (by unfold need; split <;> omega)
      (px.sep i j d) rev
      (endpoint_outside (px.band i).1 (bs i).1.1)
      (endpoint_outside (px.band j).1 (bs j).1.2.1)
  constructor
  · intro q
    have bs := fun c => (bands c).mp (q.band c)
    exact ⟨bs, fun i j d => (pairs bs i j d).mp (q.sep i j d)⟩
  · intro q
    exact ⟨fun c => (bands c).mpr (q.band c),
      fun i j d => (pairs q.band i j d).mpr (q.sep i j d)⟩

theorem lift_allowed {b : Pos} {x k : Rank}
    (hx : Allowed b x) (hk : Allowed b k) :
    Allowed (stretch b x) (imageRank x k) := by
  obtain ⟨v, pv⟩ := hx
  obtain ⟨u, pu⟩ := hk
  exact ⟨imageRank x u, (bounds_transport pv k u).mpr pu⟩

theorem unlift_allowed {b : Pos} {x z : Rank}
    (hx : Allowed b x) (hz : Allowed (stretch b x) z) :
    ∃ k, Allowed b k ∧ imageRank x k = z := by
  obtain ⟨v, pv⟩ := hx
  obtain ⟨w, pw⟩ := hz
  let k : Rank := fun c => down (x c) (z c)
  let u : Rank := fun c => down (x c) (w c)
  have cap (c : Col) : x c ≤ b.h := by
    have h₁ := (pv.band c).1.2.2.1
    have h₂ := (pv.band c).2.2.1
    omega
  have ek : imageRank x k = z := by
    funext c
    exact original_of_mark (cap c) (f := (b.col c).read)
      (pw.band c).1.1
  have eu : imageRank x u = w := by
    funext c
    exact original_of_mark (cap c) (f := (b.col c).read)
      (pw.band c).1.2.1
  refine ⟨k, ⟨u, (bounds_transport pv k u).mp ?_⟩, ek⟩
  simpa only [ek, eu] using pw

inductive Cone : Pos → Pos → Prop where
  | base (b : Pos) : Cone b b
  | step {b r : Pos} (x : Rank) (hx : Allowed b x)
      (tail : Cone (stretch b x) r) : Cone b r

theorem cone_trans {a b c : Pos} (ab : Cone a b) (bc : Cone b c) :
    Cone a c := by
  induction ab with
  | base => exact bc
  | step x hx _ ih => exact .step x hx (ih bc)

def Free (b : Pos) (c : Col) : Prop := (b.col c).top ≤ b.h

theorem free_stretch {b : Pos} {x : Rank} (hx : Allowed b x) (c : Col) :
    Free (stretch b x) c ↔ Free b c := by
  obtain ⟨u, hu⟩ := hx
  have w := width hu c
  obtain ⟨_, _, _, kind⟩ := hu.band c
  change up (x c) (b.col c).top ≤ b.h + 2 ↔ (b.col c).top ≤ b.h
  rcases kind with ⟨k, _⟩ | ⟨k, e⟩ <;>
    unfold up <;> split <;> omega

theorem free_cone {b r : Pos} (p : Cone b r) (c : Col) :
    Free r c ↔ Free b c := by
  induction p with
  | base => exact Iff.rfl
  | step x hx _ ih => exact ih.trans (free_stretch hx c)

-- A warp stores the embedding of old boundaries and the projection of
-- new physical rows. The projection need not be monotone on adjacent rows.
@[ext] structure Warp where
  push : Nat → Nat
  pull : Nat → Nat

def ident : Warp := ⟨id, id⟩

def compose (v w : Warp) : Warp :=
  ⟨fun m => w.push (v.push m), fun y => v.pull (w.pull y)⟩

def single (a : Nat) : Warp := ⟨up a, down a⟩

def addCut (w : Warp) (a : Nat) : Warp :=
  compose w (single (w.push a))

def warp (xs : List Nat) : Warp := xs.foldl addCut ident

theorem push_diamond (a b m : Nat) :
    up (up a b) (up a m) = up (up b a) (up b m) := by
  unfold up
  (repeat' split) <;> omega

theorem pull_diamond (a b y : Nat) :
    down a (down (up a b) y) = down b (down (up b a) y) := by
  unfold up down
  (repeat' split) <;> omega

theorem add_diamond (w : Warp) (a b : Nat) :
    addCut (addCut w a) b = addCut (addCut w b) a := by
  apply Warp.ext
  · funext m
    exact push_diamond _ _ _
  · funext y
    exact congrArg w.pull (pull_diamond _ _ _)

theorem fold_perm {xs ys : List Nat} (p : xs.Perm ys) (w : Warp) :
    xs.foldl addCut w = ys.foldl addCut w := by
  induction p generalizing w with
  | nil => rfl
  | cons a _ ih => exact ih (addCut w a)
  | swap a b zs =>
    exact congrArg (fun v => zs.foldl addCut v) (add_diamond w _ _)
  | trans _ _ ih₁ ih₂ => exact (ih₁ w).trans (ih₂ w)

theorem fold_compose (v : Warp) (xs : List Nat) (w : Warp) :
    xs.foldl addCut (compose v w) =
      compose v ((xs.map v.push).foldl addCut w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons a zs ih => exact ih (addCut w (v.push a))

theorem warp_cons (a : Nat) (xs : List Nat) :
    warp (a :: xs) = compose (single a) (warp (xs.map (up a))) := by
  exact fold_compose (single a) xs ident

def evalAxis (s : Axis) (xs : List Nat) : Axis :=
  ⟨(warp xs).push s.top, fun y => s.read ((warp xs).pull y)⟩

theorem eval_cons (s : Axis) (a : Nat) (xs : List Nat) :
    evalAxis s (a :: xs) = evalAxis (cutAxis s a) (xs.map (up a)) := by
  unfold evalAxis
  rw [warp_cons]
  rfl

def profile (c : Col) (xs : List Rank) : List Nat :=
  xs.map (fun k => k c)

def series (b : Pos) (xs : List Rank) : Pos :=
  ⟨b.h + 2 * xs.length, fun c => evalAxis (b.col c) (profile c xs)⟩

theorem series_nil (b : Pos) : series b [] = b := by
  cases b
  rfl

theorem series_cons (b : Pos) (x : Rank) (xs : List Rank) :
    series b (x :: xs) =
      series (stretch b x) (xs.map (imageRank x)) := by
  apply Pos.ext
  · simp [series, stretch] <;> omega
  · funext c
    change evalAxis (b.col c) (x c :: profile c xs) = _
    rw [eval_cons]
    simp only [series, stretch, profile, List.map_map, Function.comp_def,
      imageRank]

theorem series_profiles {xs ys : List Rank} (b : Pos)
    (hp : ∀ c, (profile c xs).Perm (profile c ys)) :
    series b xs = series b ys := by
  apply Pos.ext
  · change b.h + 2 * xs.length = b.h + 2 * ys.length
    have e := (hp 0).length_eq
    simp [profile] at e
    omega
  · funext c
    have e : warp (profile c xs) = warp (profile c ys) :=
      fold_perm (hp c) ident
    change evalAxis (b.col c) (profile c xs) =
      evalAxis (b.col c) (profile c ys)
    simp only [evalAxis, e]

theorem cone_series {b r : Pos} :
    Cone b r ↔
      ∃ xs : List Rank, (∀ k ∈ xs, Allowed b k) ∧ series b xs = r := by
  classical
  constructor
  · intro path
    induction path with
    | base p => exact ⟨[], by simp, series_nil p⟩
    | @step p q x hx _ ih =>
      obtain ⟨zs, hz, eq⟩ := ih
      let pre (z : Rank) : Rank := fun c => down (x c) (z c)
      have back (z : Rank) (mem : z ∈ zs) :
          Allowed p (pre z) ∧ imageRank x (pre z) = z := by
        obtain ⟨k, hk, rfl⟩ := unlift_allowed hx (hz z mem)
        have e : pre (imageRank x k) = k := by
          funext c
          exact down_up _ _
        rw [e]
        exact ⟨hk, rfl⟩
      refine ⟨x :: zs.map pre, ?_, ?_⟩
      · intro k mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact hx
        · obtain ⟨z, hm, rfl⟩ := List.mem_map.mp mem
          exact (back z hm).1
      · have e : (zs.map pre).map (imageRank x) = zs := by
          rw [List.map_map]
          calc
            _ = zs.map id := List.map_congr_left
              (fun z hz' => (back z hz').2)
            _ = zs := by simp
        rw [series_cons, e, eq]
  · rintro ⟨xs, ok, rfl⟩
    have aux (n : Nat) : ∀ (p : Pos) (ks : List Rank),
        ks.length ≤ n → (∀ k ∈ ks, Allowed p k) →
        Cone p (series p ks) := by
      induction n with
      | zero =>
        intro p ks hn _
        cases ks with
        | nil => rw [series_nil]; exact .base _
        | cons a as => simp at hn
      | succ n ih =>
        intro p ks hn hk
        cases ks with
        | nil => rw [series_nil]; exact .base _
        | cons a as =>
          have ha := hk a (by simp)
          rw [series_cons]
          apply Cone.step a ha
          apply ih
          · simp at hn ⊢
            omega
          · intro y mem
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
            exact lift_allowed ha (hk z (by simp [hz]))
    exact aux xs.length b xs (Nat.le_refl _) ok

def infRank (x y : Rank) : Rank := fun c => min (x c) (y c)
def supRank (x y : Rank) : Rank := fun c => max (x c) (y c)
def Below (x y : Rank) : Prop := ∀ c, x c ≤ y c

theorem hi_mono {h l u L U : Nat} {f : Nat → Cell}
    (a : Adj h f l u) (b : Adj h f L U) (ord : l ≤ L) : u ≤ U := by
  by_cases v : u ≤ L
  · have := b.2.2.1
    omega
  · have e : l = L := by
      by_cases eq : l = L
      · exact eq
      · exact False.elim (a.2.2.2 L (by omega) (by omega) b.1)
    by_cases e' : u ≤ U
    · exact e'
    · have := b.2.2.1
      exact False.elim (a.2.2.2 U (by omega) (by omega) b.2.1)

theorem lattice_allowed {p : Pos} {x y : Rank}
    (hx : Allowed p x) (hy : Allowed p y) :
    Allowed p (infRank x y) ∧ Allowed p (supRank x y) := by
  obtain ⟨u, a⟩ := hx
  obtain ⟨v, b⟩ := hy
  have ord (c : Col) :
      (x c ≤ y c ∧ u c ≤ v c) ∨ (y c ≤ x c ∧ v c ≤ u c) := by
    by_cases e : x c ≤ y c
    · exact .inl ⟨e, hi_mono (a.band c).1 (b.band c).1 e⟩
    · have f : y c ≤ x c := by omega
      exact .inr ⟨f, hi_mono (b.band c).1 (a.band c).1 f⟩
  constructor
  · refine ⟨infRank u v, ⟨?_, ?_⟩⟩
    · intro c
      rcases ord c with ⟨e, f⟩ | ⟨e, f⟩
      · simpa [infRank, Nat.min_eq_left e, Nat.min_eq_left f] using a.band c
      · simpa [infRank, Nat.min_eq_right e, Nat.min_eq_right f] using b.band c
    · intro i j d
      have := a.sep i j d
      have := b.sep i j d
      dsimp [infRank]
      omega
  · refine ⟨supRank u v, ⟨?_, ?_⟩⟩
    · intro c
      rcases ord c with ⟨e, f⟩ | ⟨e, f⟩
      · simpa [supRank, Nat.max_eq_right e, Nat.max_eq_right f] using b.band c
      · simpa [supRank, Nat.max_eq_left e, Nat.max_eq_left f] using a.band c
    · intro i j d
      have := a.sep i j d
      have := b.sep i j d
      dsimp [supRank]
      omega

def insertRank (x : Rank) : List Rank → List Rank
  | [] => [x]
  | y :: ys => infRank x y :: insertRank (supRank x y) ys

def sortRanks : List Rank → List Rank
  | [] => []
  | x :: xs => insertRank x (sortRanks xs)

def Chain : List Rank → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, Below x y) ∧ Chain xs

theorem insert_all {P : Rank → Prop}
    (closed : ∀ x y, P x → P y → P (infRank x y) ∧ P (supRank x y))
    (x : Rank) (xs : List Rank) (px : P x) (ps : ∀ z ∈ xs, P z) :
    ∀ z ∈ insertRank x xs, P z := by
  induction xs generalizing x with
  | nil => simpa [insertRank] using px
  | cons y ys ih =>
    have both := closed x y px (ps y (by simp))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact both.1
    · exact ih _ both.2 (fun w hw => ps w (by simp [hw])) z hz

theorem insert_chain (x : Rank) (xs : List Rank) (hc : Chain xs) :
    Chain (insertRank x xs) := by
  induction xs generalizing x with
  | nil => simp [insertRank, Chain]
  | cons y ys ih =>
    refine ⟨?_, ih _ hc.2⟩
    apply insert_all (P := Below (infRank x y))
    · intro a b ha hb
      constructor <;> intro c <;> have p := ha c <;> have q := hb c <;>
        dsimp [infRank, supRank] at * <;> omega
    · intro c
      dsimp [infRank, supRank]
      omega
    · intro z hz c
      have v := hc.1 z hz c
      dsimp [infRank]
      omega

theorem insert_profile (c : Col) (x : Rank) (xs : List Rank) :
    (profile c (insertRank x xs)).Perm (x c :: profile c xs) := by
  induction xs generalizing x with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    have hp := List.Perm.cons (infRank x y c) (ih (supRank x y))
    by_cases e : x c ≤ y c
    · simpa [profile, insertRank, infRank, supRank,
        Nat.min_eq_left e, Nat.max_eq_right e] using hp
    · have f : y c ≤ x c := by omega
      have hp' : (profile c (insertRank x (y :: ys))).Perm
          (y c :: x c :: profile c ys) := by
        simpa [profile, insertRank, infRank, supRank,
          Nat.min_eq_right f, Nat.max_eq_left f] using hp
      exact hp'.trans (List.Perm.swap _ _ _)

theorem sort_spec (p : Pos) (xs : List Rank)
    (ok : ∀ x ∈ xs, Allowed p x) :
    Chain (sortRanks xs) ∧
    (∀ x ∈ sortRanks xs, Allowed p x) ∧
    (∀ c, (profile c (sortRanks xs)).Perm (profile c xs)) := by
  induction xs with
  | nil => exact ⟨True.intro, by simp [sortRanks], fun _ => .refl _⟩
  | cons x xs ih =>
    obtain ⟨hc, ha, hp⟩ := ih (fun y hy => ok y (by simp [hy]))
    refine ⟨insert_chain x _ hc,
      insert_all (fun _ _ => lattice_allowed) x _ (ok x (by simp)) ha, ?_⟩
    intro c
    exact (insert_profile c x _).trans (.cons (x c) (hp c))

theorem sorted_cone {p r : Pos} (path : Cone p r) :
    ∃ xs : List Rank, Chain xs ∧ (∀ x ∈ xs, Allowed p x) ∧ series p xs = r := by
  obtain ⟨ys, ok, eq⟩ := cone_series.mp path
  obtain ⟨hc, ha, hp⟩ := sort_spec p ys ok
  exact ⟨sortRanks ys, hc, ha, (series_profiles p hp).trans eq⟩

theorem clear_bounds {p : Pos} {l u : Rank} {r : Nat}
    (bands : ∀ c, Band p.h (p.col c) (l c) (u c))
    (low : ∀ c, l c + 1 ≤ r) (high : ∀ c, r + 4 ≤ u c) :
    Bounds p l u := by
  refine ⟨bands, ?_⟩
  intro i j d
  have a := low i
  have b := high j
  unfold need
  split <;> omega

theorem same_below_upper {h l u y : Nat} {s : Axis}
    (g : Band h s l u) (hy : y < u) :
    (cutAxis s l).read y = s.read y := by
  by_cases lo : y ≤ l
  · simp [cutAxis, down, lo]
  · have ly : l < y := by omega
    have cap := g.2.2.1
    have periodic : s.read y = s.read (y - 2) := by
      apply Classical.byContradiction
      intro ne
      exact g.1.2.2.2 y ly hy
        (Or.inr (Or.inr ⟨by omega, by omega, ne⟩))
    simpa [cutAxis, down, lo] using periodic.symm

theorem common_cut_eq {p : Pos} {l u : Rank} {q : Nat}
    (bands : ∀ c, Band p.h (p.col c) (l c) (u c))
    (topMark : ∀ c, Mark p.h (p.col c).read (p.col c).top)
    (lower : ∀ c, l c ≤ q) (upper : ∀ c, q < u c) :
    stretch p (fun _ => q) = stretch p l := by
  apply Pos.ext
  · rfl
  · funext c
    apply Axis.ext
    · have alt := endpoint_outside (bands c).1 (topMark c)
      have lo := lower c
      have hi := upper c
      change up q (p.col c).top = up (l c) (p.col c).top
      unfold up
      (repeat' split) <;> omega
    · funext y
      have lo := lower c
      by_cases a : y ≤ l c
      · have b : y ≤ q := by omega
        simp [stretch, cutAxis, down, a, b]
      · by_cases b : y ≤ q
        · have hi := upper c
          have e := same_below_upper (bands c) (y := y) (by omega)
          change (p.col c).read (down q y) = ((stretch p l).col c).read y
          dsimp [stretch]
          rw [e]
          simp [down, b]
        · simp [stretch, cutAxis, down, a, b]

theorem common_cut_in_cone {p : Pos} {l u : Rank} {r : Nat}
    (bands : ∀ c, Band p.h (p.col c) (l c) (u c))
    (topMark : ∀ c, Mark p.h (p.col c).read (p.col c).top)
    (low : ∀ c, l c + 1 ≤ r) (high : ∀ c, r + 4 ≤ u c) :
    Cone p (stretch p (fun _ => r)) := by
  rw [common_cut_eq bands topMark
    (fun c => by have := low c; omega)
    (fun c => by have := high c; omega)]
  exact .step l ⟨u, clear_bounds bands low high⟩ (.base _)

-- The smaller position in the compression counterexample.
def constantSmall : Pos :=
  ⟨6, fun c => ⟨6, fun y =>
    if y = 0 then .floor
    else if y < 6 then .stone (c.val % 2 == 1)
    else .air⟩⟩

theorem constantSmall_no_shape (k : Rank) : ¬ Allowed constantSmall k := by
  rintro ⟨u, hu⟩
  have wide := width hu (0 : Col)
  obtain ⟨_, two, _, mat | air⟩ := hu.band (0 : Col)
  · obtain ⟨lt, ne⟩ := mat
    change k 0 < 6 at lt
    have a : k 0 ≠ 0 := by omega
    have b : k 0 - 1 ≠ 0 := by omega
    have d : k 0 - 1 < 6 := by omega
    exact ne (by simp [constantSmall, a, b, lt, d])
  · obtain ⟨l, h⟩ := air
    change k 0 = 6 + 1 at l
    change u 0 = 6 + 1 at h
    omega

theorem constantSmall_cone {p : Pos} (path : Cone constantSmall p) :
    p = constantSmall := by
  cases path with
  | base => rfl
  | step k hk _ => exact False.elim (constantSmall_no_shape k hk)

end PairLeaf180.SW
