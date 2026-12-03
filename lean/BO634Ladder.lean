import ForcingLadder

namespace PairLeaf180.MidCut.BO634
open SW Paired

@[simp] private theorem valSlot3 : (3 : Slot).val = 3 := rfl
@[simp] private theorem valCol3 : (3 : Col).val = 3 := rfl
@[simp] private theorem valCol4 : (4 : Col).val = 4 := rfl
@[simp] private theorem valCol5 : (5 : Col).val = 5 := rfl

-- Physical rows are one-based. These sets include the next Black drop
-- in each playable column of the forcing family.
def mask (c y : Nat) : Prop :=
  if c = 0 then y = 1 ∨ y = 3 ∨ y = 5 ∨ (8 ≤ y ∧ y % 2 = 0)
  else if c = 1 then y % 2 = 1
  else if c = 2 then y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 6 ∨ (9 ≤ y ∧ y % 2 = 1)
  else if c = 3 then y = 2 ∨ y = 4 ∨ y = 6 ∨ (9 ≤ y ∧ y % 2 = 1)
  else if c = 4 then y ≤ 2 else y ≤ 3

instance (c y : Nat) : Decidable (mask c y) := by unfold mask; infer_instance

def BlackIn (p : Pos) : Prop := ∀ c y, (p.col c).read y = .stone false → mask c.val y

theorem mask_no_four {p : Pos} (cover : BlackIn p) : ¬Four p false := by
  rintro ⟨cs, off, b, pat, hb, all⟩
  have a := cover _ _ (all 0).2
  have d := cover _ _ (all 1).2
  have e := cover _ _ (all 2).2
  have f := cover _ _ (all 3).2
  have col0 := (cs 0).isLt
  have col3 := (cs 3).isLt
  rcases pat with ⟨v,o⟩ | ⟨v,o | o | o⟩
  · rw [v 1,o 1] at d; rw [v 2,o 2] at e; rw [v 3,o 3] at f; rw [o 0] at a
    have h : (cs 0).val = 0 ∨ (cs 0).val = 1 ∨ (cs 0).val = 2 ∨
        (cs 0).val = 3 ∨ (cs 0).val = 4 ∨ (cs 0).val = 5 := by omega
    rcases h with h|h|h|h|h|h <;> simp [mask,h] at a d e f <;> omega
  all_goals
    rw [v 1,o 1] at d; rw [v 2,o 2] at e; rw [v 3,o 3] at f; rw [o 0] at a
    rw [v 3] at col3
    have h : (cs 0).val = 0 ∨ (cs 0).val = 1 ∨ (cs 0).val = 2 := by
      change (cs 0).val + 3 < 6 at col3
      omega
    rcases h with h|h|h <;> simp [mask,h] at a d e f <;> omega

theorem cover_after {p : Pos} (h : BlackIn p) (c : Col) (w : Bool)
    (ok : w = false → mask c.val (p.col c).top) : BlackIn (play p c w) := by
  intro j y cell
  by_cases eq : j = c
  · subst j
    by_cases top : y = (p.col c).top
    · subst y
      simp [play,putAxis] at cell
      exact ok cell
    · exact h c y (by simpa [play,putAxis,top] using cell)
  · exact h j y (by simpa [play,eq] using cell)

def length (H n : Nat) (c : Col) : Nat :=
  if c.val = 0 then H-3 else if c.val = 1 then H else if c.val = 2 then n
  else if c.val = 3 then H else if c.val = 4 then 1 else 2

def color (c : Col) (i : Nat) : Bool := !decide (mask c.val (i+1))
def board (H n : Nat) : Pos := prefixPos H (length H n) color

theorem board_cover (H n : Nat) : BlackIn (board H n) := by
  intro c y v
  cases y with
  | zero => simp [board,prefixPos,prefixAxis] at v
  | succ i =>
    simp only [board,prefixPos,prefixAxis] at v
    split at v
    · simpa [color] using v
    · contradiction

theorem next_cover {H n : Nat} (he : H%2=0) (hh : 14≤H) (ne : n%2=0) (hn : 8≤n)
    (c : Col) (fr : Free (board H n) c) : BlackIn (play (board H n) c false) := by
  apply cover_after (board_cover H n)
  intro _
  have hc:=c.isLt
  have casesC : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by
    rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 ∨ c.val=3 ∨ c.val=4 ∨ c.val=5 by omega) with h|h|h|h|h|h
    all_goals first | exact .inl (Fin.ext h) | exact .inr (.inl (Fin.ext h)) |
      exact .inr (.inr (.inl (Fin.ext h))) | exact .inr (.inr (.inr (.inl (Fin.ext h)))) |
      exact .inr (.inr (.inr (.inr (.inl (Fin.ext h))))) | exact .inr (.inr (.inr (.inr (.inr (Fin.ext h)))))
  rcases casesC with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [board,prefixPos,prefixAxis,length,Free,mask] at fr ⊢ <;> omega

-- A legal White move that completes four wins even if the input has
-- already reached a White terminal position.
theorem finish {p : Pos} (nb : BlackIn p) (e : Col) (free : Free p e)
    (line : Four (play p e true) true) : WWin true p := by
  by_cases w : Four p true
  · exact .terminal w (mask_no_four nb)
  · exact .white ⟨mask_no_four nb,w,e,free⟩ e free
      (.terminal line (mask_no_four (cover_after nb e true (by simp))))

-- The arithmetic tactic below reads one physical cell after a Black drop
-- and a White reply. Column indices in the two windows are all concrete.
private theorem whiteCell {p : Pos} {c : Col} {y : Nat} {w : Bool} (j : Col)
    (keep : j ≠ c ∨ y ≠ (p.col j).top) (old : (p.col j).read y = .stone true) :
    ((play p c w).col j).read y = .stone true := by
  rcases keep with diff | row
  · simpa [play,diff] using old
  · by_cases eq : j=c
    · subst j; simpa [play,putAxis,row] using old
    · simpa [play,eq] using old

private theorem topWhite (p : Pos) (j : Col) :
    ((play p j true).col j).read (p.col j).top = .stone true := by simp [play,putAxis]

private theorem cell {H n y : Nat} {j : Col} (hy : 0 < y) (below : y ≤ length H n j)
    (w : ¬ mask j.val y) : ((board H n).col j).read y = .stone true := by
  cases y with
  | zero => omega
  | succ k => simp [board,prefixPos,prefixAxis,color,show k < length H n j by omega,w]

private theorem cols4 (i : Slot) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have := i.isLt
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 by omega) with a|a|a|a
  all_goals first | exact Or.inl (Fin.ext a) | exact Or.inr (Or.inl (Fin.ext a)) |
    exact Or.inr (Or.inr (Or.inl (Fin.ext a))) | exact Or.inr (Or.inr (Or.inr (Fin.ext a)))

def axis (i : Slot) : Col := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

theorem diagonal {H n : Nat} (he : H%2=0) (hh : 14≤H) (ne : n%2=0)
    (hn : 8≤n) (cap : n+2≤H) (c : Col) (diff : c ≠ 2) :
    Four (play (play (board H n) c false) 2 true) true := by
  refine ⟨axis,(·.val),n-1,Or.inr ⟨fun i => by simp [axis],Or.inr (Or.inl (fun _ => rfl))⟩,by omega,?_⟩
  intro i
  rcases cols4 i with rfl|rfl|rfl|rfl
  all_goals constructor
  any_goals change _ ≤ H; simp <;> omega
  · change (((play (play (board H n) c false) 2 true).col 0).read (n-1)) = _
    apply whiteCell _ (.inl (by decide))
    refine whiteCell _ (.inr ?_) ?_
    · simp [board,prefixPos,prefixAxis,length]; omega
    · apply cell (by omega) <;> simp [length,mask] <;> omega
  · change (((play (play (board H n) c false) 2 true).col 1).read (n-1+1)) = _
    apply whiteCell _ (.inl (by decide))
    refine whiteCell _ (.inr ?_) ?_
    · simp [board,prefixPos,prefixAxis,length]; omega
    · apply cell (by omega) <;> simp [length,mask] <;> omega
  · change (((play (play (board H n) c false) 2 true).col 2).read (n-1+2)) = _
    have e : n-1+2 = ((play (board H n) c false).col 2).top := by
      simp [play,Ne.symm diff,board,prefixPos,prefixAxis,length]; omega
    rw [e]; exact topWhite _ _
  · change (((play (play (board H n) c false) 2 true).col 3).read (n-1+3)) = _
    apply whiteCell _ (.inl (by decide))
    refine whiteCell _ (.inr ?_) ?_
    · simp [board,prefixPos,prefixAxis,length]; omega
    · apply cell (by omega) <;> simp [length,mask] <;> omega

theorem horizontal {H n : Nat} (he : H%2=0) (hh : 14≤H) (cap : n+2=H) :
    Four (play (play (board H n) 2 false) 0 true) true := by
  refine ⟨axis,fun _ => 0,n,Or.inr ⟨fun i => by simp [axis],Or.inl (fun _ => rfl)⟩,by omega,?_⟩
  intro i
  rcases cols4 i with rfl|rfl|rfl|rfl
  all_goals constructor
  any_goals change _ ≤ H; simp <;> omega
  · change (((play (play (board H n) 2 false) 0 true).col 0).read n) = _
    have e : n = ((play (board H n) 2 false).col 0).top := by
      simp [play,board,prefixPos,prefixAxis,length]; omega
    rw [e]; exact topWhite _ _
  all_goals
    apply whiteCell _ (.inl (by decide))
    refine whiteCell _ (.inr ?_) ?_
    · simp [board,prefixPos,prefixAxis,length,axis] <;> omega
    · apply cell (by omega) <;> simp [length,mask,axis] <;> omega

theorem advance {H n : Nat} (ne : n%2=0) (hn : 8≤n) :
    play (play (board H n) 2 false) 2 true = board H (n+2) := by
  unfold board
  rw [prefix_play (c := 2) (x := false) (by simp [color,mask,length]; omega)]
  rw [prefix_play (c := 2) (x := true) (by simp [color,mask,length,bump]; omega)]
  congr 1
  funext j
  by_cases eq : j=2
  · subst j; simp [bump,length]
  · have h : j.val ≠ 2 := fun e => eq (Fin.ext e)
    simp [bump,length,eq,h]

theorem ladder {H n : Nat} (he : H%2=0) (hh : 14≤H) (ne : n%2=0) (hn : 8≤n) (cap : n+2≤H) :
    WWin false (board H n) := by
  apply forcing_ladder (board H) (fun t => H-t) (fun t => t%2=0 ∧ 8≤t ∧ t+2≤H) _ _ n ⟨ne,hn,cap⟩
  · intro t ht
    by_cases w : Four (board H t) true
    · exact .inl ⟨w,mask_no_four (board_cover H t)⟩
    · refine .inr ⟨mask_no_four (board_cover H t),w,2,?_⟩
      simp [Free,board,prefixPos,prefixAxis,length]; omega
  · rintro t ⟨parity,low,space⟩ c hc
    have nb := next_cover he hh parity low c hc
    by_cases eq : c=2
    · subst c
      by_cases endRow : t+2=H
      · left
        apply finish nb 0 _ (horizontal he hh endRow)
        simp [Free,play,board,prefixPos,prefixAxis,length]; omega
      · have f : Free (play (board H t) 2 false) 2 := by
          simp [Free,play,putAxis,board,prefixPos,prefixAxis,length]; omega
        by_cases win : Four (play (board H t) 2 false) true
        · exact .inl (.terminal win (mask_no_four nb))
        · exact .inr ⟨2,t+2,⟨mask_no_four nb,win,2,f⟩,f,advance parity low,
            ⟨by omega,by omega,by omega⟩,by omega⟩
    · left
      apply finish nb 2 _ (diagonal he hh parity low space c eq)
      simp [Free,play,Ne.symm eq,board,prefixPos,prefixAxis,length]; omega

#print axioms valSlot3
#print axioms valCol3
#print axioms valCol4
#print axioms valCol5
#print axioms whiteCell
#print axioms topWhite
#print axioms cell
#print axioms cols4
#print axioms mask_no_four
#print axioms cover_after
#print axioms board_cover
#print axioms next_cover
#print axioms finish
#print axioms diagonal
#print axioms horizontal
#print axioms advance
#print axioms ladder
end PairLeaf180.MidCut.BO634
