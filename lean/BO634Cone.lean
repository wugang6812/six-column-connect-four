import BO634Match
namespace PairLeaf180.MidCut.BO634
open SW Paired Check

private theorem mark_before {H l u y : Nat} {s : Axis} (band : Band H s l u)
    (mark : Mark H s.read y) (before : y < u) : y ≤ l := by
  have adj := band.1.2.2.2
  by_cases e : l < y
  · exact False.elim (adj y e before mark)
  · omega

private theorem filled_cut {n k : Nat} (w : Nat → Bool) (lo : 2 ≤ k) (hi : k ≤ n)
    (period : ∀ i, k ≤ i → w i = w (i-2)) :
    cutAxis (prefixAxis n w) k = prefixAxis (n+2) w := by
  apply Axis.ext
  · simp [cutAxis,prefixAxis,up,show ¬ n+1 ≤ k by omega]
  funext y
  cases y with
  | zero => simp [cutAxis,down,prefixAxis]
  | succ i =>
    by_cases e : i+1 ≤ k
    · simp [cutAxis,down,prefixAxis,e,show i<n by omega,show i<n+2 by omega]
    · have a : i+1-2=(i-2)+1 := by omega
      have b : i-2<n ↔ i<n+2 := by omega
      simp [cutAxis,down,prefixAxis,e,a,b,period i (by omega)]

private theorem air_cut (n : Nat) (w : Nat → Bool) :
    cutAxis (prefixAxis n w) (n+2) = prefixAxis n w := by
  apply Axis.ext
  · simp [cutAxis,prefixAxis,up]
  funext y
  cases y with
  | zero => simp [cutAxis,down,prefixAxis]
  | succ i =>
    by_cases e : i+1≤n+2
    · simp [cutAxis,down,prefixAxis,e]
    · have a : i+1-2=(i-2)+1 := by omega
      simp [cutAxis,down,prefixAxis,e,a,show ¬ i-2<n by omega,show ¬ i<n by omega]

private theorem suffix_cut_bounds {H n : Nat} (height : 14≤H) (lo : 8≤n)
    {k u : Rank} (b : Bounds (board H n) k u) : 8≤k 0 ∧ 9≤k 2 ∧ 9≤k 3 := by
  have last : k 5=4 := by
    rcases (b.band 5).2.2.2 with ⟨lt,ne⟩|⟨air,_⟩
    · have low := (b.band 5).2.1
      change k 5 < 3 at lt
      have val : k 5=2 := by omega
      rw [val] at ne
      exact False.elim (ne (by rfl))
    · exact air
  have sep2 := b.sep 5 2 (by decide)
  change k 5+4 ≤ u 2 at sep2
  have m7 : Mark H ((board H n).col 2).read 7 := by
    right; right
    refine ⟨by decide,by omega,?_⟩
    simp [board,prefixPos,prefixAxis,length,color,mask,show 6<n by omega,show 4<n by omega]
  have m9 : Mark H ((board H n).col 2).read 9 := by
    right; right; refine ⟨by decide,by omega,?_⟩
    by_cases e : 8<n
    all_goals simp [board,prefixPos,prefixAxis,length,color,mask,e,show 6<n by omega]
  have low7 := mark_before (b.band 2) m7 (by omega)
  have width2 := width b 2
  have low9 := mark_before (b.band 2) m9 (by omega)
  have sep3 := b.sep 2 3 (by decide)
  change k 2+2 ≤ u 3 at sep3
  have m3 : Mark H ((board H n).col 3).read 9 := by
    right; right; refine ⟨by decide,by omega,?_⟩
    simp [board,prefixPos,prefixAxis,length,color,mask,show 8<H by omega,show 6<H by omega]
  have low3 := mark_before (b.band 3) m3 (by omega)
  have sep0 := b.sep 3 0 (by decide)
  change k 3+4 ≤ u 0 at sep0
  have m0 : Mark H ((board H n).col 0).read 8 := by
    right; right; refine ⟨by decide,by omega,?_⟩
    simp [board,prefixPos,prefixAxis,length,color,mask,show 7<H-3 by omega,show 5<H-3 by omega]
  exact ⟨mark_before (b.band 0) m0 (by omega),low9,low3⟩

private theorem color_eq {j : Col} {i t : Nat} (s : mask j.val (i+1) ↔ mask j.val (t+1)) :
    color j i = color j t := by
  by_cases a : mask j.val (i+1)
  · simp [color,a,s.mp a]
  · have b : ¬ mask j.val (t+1) := fun h => a (s.mpr h)
    simp [color,a,b]

theorem stretch_family {H n : Nat} (height : 14≤H) (lo : 8≤n) {k : Rank}
    (hk : Allowed (board H n) k) :
    stretch (board H n) k = board (H+2) (if k 2≤n then n+2 else n) := by
  obtain ⟨u,b⟩ := hk
  obtain ⟨k0,k2,k3⟩ := suffix_cut_bounds height lo b
  have interior (c : Col) (size : H-3 ≤ length H n c) : k c ≤ length H n c := by
    have upper := (b.band c).2.2.1
    have wide := width b c
    rcases (b.band c).2.2.2 with ⟨lt,_⟩|⟨air,_⟩
    · change k c < length H n c + 1 at lt; omega
    · change k c = length H n c + 1 + 1 at air
      change u c ≤ H+1 at upper; omega
  have air4 : k 4=3 := by
    have low := (b.band 4).2.1
    rcases (b.band 4).2.2.2 with ⟨lt,_⟩|⟨air,_⟩
    · change k 4 < 2 at lt; omega
    · exact air
  have air5 : k 5=4 := by
    rcases (b.band 5).2.2.2 with ⟨lt,ne⟩|⟨air,_⟩
    · have low := (b.band 5).2.1
      change k 5 < 3 at lt
      rw [show k 5=2 by omega] at ne
      exact False.elim (ne (by rfl))
    · exact air
  apply Pos.ext
  · rfl
  funext c
  have cc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by
    have bound:=c.isLt
    rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 by omega) with h|h|h|h|h|h
    all_goals first | exact .inl (Fin.ext h) | exact .inr (.inl (Fin.ext h)) |
      exact .inr (.inr (.inl (Fin.ext h))) | exact .inr (.inr (.inr (.inl (Fin.ext h)))) |
      exact .inr (.inr (.inr (.inr (.inl (Fin.ext h))))) | exact .inr (.inr (.inr (.inr (.inr (Fin.ext h)))))
  rcases cc with rfl|rfl|rfl|rfl|rfl|rfl
  · change cutAxis (prefixAxis (H-3) (color 0)) (k 0) = prefixAxis (H+2-3) (color 0)
    rw [show H+2-3=(H-3)+2 by omega]
    apply filled_cut _ (by omega) (interior 0 (Nat.le_refl _))
    intro i hi
    have same : mask 0 (i+1) ↔ mask 0 (i-2+1) := by simp [mask]; omega
    exact color_eq same
  · change cutAxis (prefixAxis H (color 1)) (k 1) = prefixAxis (H+2) (color 1)
    apply filled_cut _ (b.band 1).2.1 (interior 1 (by simp [length]))
    intro i hi; have := (b.band 1).2.1
    simp [color,mask]; omega
  · change cutAxis (prefixAxis n (color 2)) (k 2) = prefixAxis (if k 2≤n then n+2 else n) (color 2)
    by_cases e : k 2 ≤ n
    · rw [if_pos e]; apply filled_cut _ (by omega) e
      intro i hi
      have same : mask 2 (i+1) ↔ mask 2 (i-2+1) := by simp [mask]; omega
      exact color_eq same
    · rw [if_neg e]
      have air : k 2=n+2 := by
        rcases (b.band 2).2.2.2 with ⟨lt,_⟩|⟨a,_⟩
        · change k 2 < n+1 at lt; omega
        · exact a
      rw [air]; exact air_cut _ _
  · change cutAxis (prefixAxis H (color 3)) (k 3) = prefixAxis (H+2) (color 3)
    apply filled_cut _ (by omega) (interior 3 (by simp [length]))
    intro i hi
    have same : mask 3 (i+1) ↔ mask 3 (i-2+1) := by simp [mask]; omega
    exact color_eq same
  · change cutAxis (prefixAxis 1 (color 4)) (k 4) = prefixAxis 1 (color 4)
    rw [air4]; exact air_cut _ _
  · change cutAxis (prefixAxis 2 (color 5)) (k 5) = prefixAxis 2 (color 5)
    rw [air5]; exact air_cut _ _

theorem ladder_cone {p r : Pos} (path : Cone p r) {H n : Nat} (eq : p=board H n)
    (he : H%2=0) (height : 14≤H) (ne : n%2=0) (lo : 8≤n) (room : n+2≤H) :
    WWin false r := by
  induction path generalizing H n with
  | base p => rw [eq]; exact ladder he height ne lo room
  | step k hk tail ih =>
    have entry := (congrArg (fun q => stretch q k) eq).trans (stretch_family height lo (eq ▸ hk))
    by_cases e : k 2 ≤ n
    · rw [if_pos e] at entry
      exact ih entry (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [if_neg e] at entry
      exact ih entry (by omega) (by omega) ne lo (by omega)

theorem ladderB_cone_sound {p : Pos} (stack : ∀ c, Stack (p.col c)) {H n : Nat}
    (ok : ladderB p H n = true) : ∀ r, Cone p r → WWin false r := by
  simp only [ladderB,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨he,hi,ne,lo,room⟩,same⟩ := ok
  have eq := samePosB_spec stack (fun _ => prefixAxis_stack _ _) same
  intro r path
  exact ladder_cone path eq he hi ne lo room

#print axioms mark_before
#print axioms color_eq
#print axioms filled_cut
#print axioms air_cut
#print axioms suffix_cut_bounds
#print axioms stretch_family
#print axioms ladder_cone
#print axioms ladderB_cone_sound
end PairLeaf180.MidCut.BO634
