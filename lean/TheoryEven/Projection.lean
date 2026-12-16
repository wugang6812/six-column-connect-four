import TheoryEven.Pairing
import TheoryEven.Book

/-! ## Projected -/

/- At the information height K a column is retired. Every subsequent
   Black stone there is answered by a White stone directly above it.
   A ghost Black stone in row K of each retired column suffices for all
   safety tests. The physical meaning here is false = Black, true = White. -/
namespace C4EvenTheory
variable {w K H : Nat} {b q : Board w} {i : Fin w}

def projectLocks (b : Board w) (K : Nat) (c : Fin w) := decide (b.ht c = K)

def ghost (b : Board w) (K : Nat) :=
  capped b (fun c => if b.ht c = K then K+1 else b.ht c)

def ProjectedWin (b : Board w) (K H : Nat) :=
  CoverWin (raise b H) (projectLocks b K)

private def projectRoof (b : Board w) (K H : Nat) :=
  capped (raise b H) (lockLimit (raise b H) (projectLocks b K))

private structure Clip (K : Nat) (q g : Board w) : Prop where
  room : K < g.h
  ht : ∀ i, g.ht i = min (K+1) (q.ht i)
  keep : ∀ i y, y ≤ K → y < q.ht i → g.stone i y = q.stone i y
  alt : ∀ i y, K ≤ y → y < q.ht i → q.stone i y = decide (y%2 ≠ K%2)

private theorem clipStart (board : b.h = K+2) (h : K+2 ≤ H) (v : ∀ i, b.ht i ≤ K) :
    Clip K (projectRoof b K H) (ghost b K) := by
  refine ⟨by simp [ghost,capped,board],?_,?_,?_⟩
  · intro j
    have := v j
    simp only [projectRoof,ghost,capped,raise,lockLimit,projectLocks,decide_eq_true_eq]
    split <;> omega
  · intro j y _ _; rfl
  · intro j y lo hi
    simp only [projectRoof,capped,raise,lockLimit,projectLocks,decide_eq_true_eq] at hi ⊢
    have := v j
    have eq : b.ht j = K := by split at hi <;> first | assumption | omega
    simp [eq,Nat.not_lt.mpr lo]

private theorem clipAttack {g : Board w} (s : Clip K q g) (free : q.ht i < K) :
    Clip K (play q i false) (play g i false) := by
  have eq : g.ht i = q.ht i := by rw [s.ht]; omega
  refine ⟨s.room,?_,?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst j; simp [play,eq]; omega
    simpa [play,e] using s.ht j
  · intro j y lo hi
    by_cases e : j = i
    · subst j
      simp only [play,ite_true,true_and,eq] at hi ⊢
      split
      · rfl
      exact s.keep _ _ lo (by omega)
    simp only [play,e,false_and,ite_false] at hi ⊢
    exact s.keep _ _ lo hi
  · intro j y lo hi
    by_cases e : j = i
    · subst j; simp [play] at hi; omega
    simp only [play,e,false_and,ite_false] at hi ⊢
    exact s.alt _ _ lo hi

/-- Above K every opponent stone has the same row parity. A vertical
    or diagonal crossing that region is impossible. A horizontal line
    entirely above K is already visible at row K. -/
private theorem clipFour {g : Board w} (s : Clip K q g) (win : Four q false) :
    Four g false := by
  obtain ⟨cs,off,z,pat,cells⟩ := win
  have room := s.room
  by_cases low : ∀ j, z+off j ≤ K
  · refine ⟨cs,off,z,pat,fun j => ?_⟩
    obtain ⟨_,m,r⟩ := cells j
    have l := low j
    exact ⟨by omega,by rw [s.ht]; omega,(s.keep _ _ l m).trans r⟩
  have color (j : Fin 4) (high : K ≤ z+off j) : (z+off j)%2 = K%2 := by
    have h := (cells j).2.2
    rw [s.alt _ _ high (cells j).2.1] at h
    simpa using h
  have slope (u v : Fin 4) (first : off u = 3) (second : off v = 2)
      (endAt : ∀ j, off j ≤ 3) : False := by
    have high : K < z+3 := Nat.lt_of_not_ge fun l =>
      low (fun j => Nat.le_trans (Nat.add_le_add_left (endAt j) _) l)
    have := color u (by omega)
    have := color v (by omega)
    omega
  rcases pat with ⟨_,up⟩|⟨line,flat|up|dn⟩
  · exact (slope 3 2 (up 3) (up 2) fun j => by rw [up]; omega).elim
  · have high : K < z := Nat.lt_of_not_ge fun l => low (fun j => by rw [flat]; exact l)
    refine ⟨cs,off,K,.inr ⟨line,.inl flat⟩,fun j => ?_⟩
    have hi := (cells j).2.1
    rw [flat] at hi ⊢
    simp only [Nat.add_zero] at hi ⊢
    refine ⟨room,by rw [s.ht]; omega,?_⟩
    rw [s.keep _ _ (Nat.le_refl _) (by omega),s.alt _ _ (Nat.le_refl _) (by omega)]
    simp
  · exact (slope 3 2 (up 3) (up 2) fun j => by rw [up]; omega).elim
  · exact (slope 0 1 (dn 0) (dn 1) fun j => by rw [dn]; omega).elim

private theorem projectOK (h : K+2 ≤ H) (par : H%2 = K%2) (v : ∀ i, b.ht i ≤ K) :
    LockOK (raise b H) (projectLocks b K) := by
  intro j
  have := v j
  simp only [projectLocks,raise,decide_eq_true_eq]
  exact ⟨by omega,fun _ => by omega⟩

private theorem belowAttack (e : Below b q) (ht : b.ht i = q.ht i) :
    Below (play b i false) (play q i false) := by
  refine ⟨e.height,fun j => ?_,fun j y g => ?_⟩
  · have := e.le j
    simp only [play]; split <;> omega
  · by_cases eq : j = i
    · subst j
      simp only [play,ite_true,true_and,← ht] at g ⊢
      split
      · rfl
      exact e.agree _ _ (by omega)
    simp only [play,eq,false_and,ite_false] at g ⊢
    exact e.agree _ _ g

private theorem projectFour (board : b.h = K+2) (h : K+2 ≤ H) (hit : Four b true) :
    Four (raise b H) true := by
  obtain ⟨cs,off,z,pat,cells⟩ := hit
  exact ⟨cs,off,z,pat,fun j => ⟨Nat.lt_of_lt_of_le (cells j).1 (by
    change b.h ≤ H; omega),(cells j).2⟩⟩

theorem projectSafe (board : b.h = K+2) (h : K+2 ≤ H)
    (v : ∀ i, b.ht i ≤ K) (safe : ¬ Four (ghost b K) false)
    {q : Board w} (cover : PassiveCover (raise b H) (projectLocks b K) q) : ¬ Four q false :=
  fun f => safe (clipFour (clipStart board h v) (cover.high.four f))

theorem projectedTerminal (board : b.h = K+2) (h : K+2 ≤ H)
    (v : ∀ i, b.ht i ≤ K) (win : Four b true) (safe : ¬ Four (ghost b K) false) :
    ProjectedWin b K H := by
  intro q cover
  exact .terminal (cover.low.four (projectFour board h win))
    (projectSafe board h v safe cover)

theorem projectedReal (board : b.h = K+2) (h : K+2 ≤ H) (par : H%2 = K%2)
    (v : ∀ i, b.ht i ≤ K) (win : ProjectedWin b K H) :
    WinFor false (raise b H) := by
  have fit : b.h ≤ H := by omega
  exact win _ (projectOK (by omega : K+2 ≤ H) par v).start

/-- When Black reaches K from an active file, White may still win in
    that file immediately by playing at row K. Only a nonterminal edge
    must leave the representative stacks at or below K. -/
theorem projectedFinish (board : b.h = K+2) (h : K+2 ≤ H) (par : H%2 = K%2)
    (v : ∀ i, b.ht i ≤ K) (space : ∃ i, b.ht i < K)
    (active : ∀ i, b.ht i < K → ¬ Four (play (ghost b K) i false) false ∧
        ∃ d, ((play b i false).ht d < K ∨ d = i) ∧
          (Four (play (play b i false) d true) true ∨
            ((play b i false).ht d < K ∧ ProjectedWin (play (play b i false) d true) K H))) :
    ProjectedWin b K H := by
  let L := projectLocks b K
  let R := raise b H
  have ok : LockOK R L := projectOK h par v
  have guard (j : Fin w) (lt : b.ht j < K) :
      ¬ Four (play (projectRoof b K H) j false) false := by
    have free : (projectRoof b K H).ht j < K := by
      simp [projectRoof,capped,lockLimit,projectLocks,Nat.ne_of_lt lt,raise,lt]
    exact fun f => (active j lt).1 (clipFour (clipAttack (clipStart board h v) free) f)
  obtain ⟨a,small⟩ := space
  have clear : ¬ Four (projectRoof b K H) false :=
    fun f => guard a small ((below_play ..).four f)
  intro b₀ start
  refine forceWhite (PassiveCover R L) start (fun f => clear (start.high.four f)) ?_
  intro q cover _ _
  have un : L a = false := by simp [L,projectLocks,Nat.ne_of_lt small]
  refine ⟨⟨a,(cover.legal un).mpr (by change b.ht a < H; omega)⟩,fun j f => ?_⟩
  cases locked : L j with
  | true =>
    obtain ⟨free,back⟩ := cover.locked ok locked f
    exact ⟨fun hit => clear (back.high.four ((below_play ..).four hit)),j,free,.inl back⟩
  | false =>
    have lt : b.ht j < K := by
      simp [L,projectLocks] at locked
      have := v j
      omega
    have level : q.ht j = (capped R (lockLimit R L)).ht j := by
      simp [capped,lockLimit,locked,cover.unlocked locked]
    have safe : ¬ Four (play q j false) false :=
      fun hit => guard j lt ((belowAttack cover.high level).four hit)
    obtain ⟨_,d,leg,next⟩ := active j lt
    have ld : b.ht d < K := by
      rcases leg with low | rfl
      · simp only [play] at low; split at low <;> omega
      · exact lt
    have openD : L d = false := by simp [L,projectLocks,Nat.ne_of_lt ld]
    have after := cover.active locked false
    have legal : Free (play q j false) d :=
      (after.legal openD).mpr (by change (play b j false).ht d < H; simp only [play]; split <;> omega)
    have child := after.active openD true
    refine ⟨safe,d,legal,.inr ?_⟩
    rcases next with hit|⟨low,win⟩
    · exact .terminal (child.low.four (projectFour (b := play (play b j false) d true)
        board h hit)) (whiteClear safe)
    · have bound (r : Fin w) : (play (play b j false) d true).ht r ≤ K := by
        by_cases e : r = d
        · subst r; simpa only [play,ite_true] using Nat.succ_le_of_lt low
        have := v r
        simp only [play,ite_eq_right e]
        split <;> grind
      refine win _ (child.more (projectOK h par bound) ?_)
      intro r hit
      have er : r ≠ j := by intro eq; subst r; simp [locked] at hit
      have ed : r ≠ d := by intro eq; subst r; simp [openD] at hit
      simpa [L,projectLocks,play,er,ed] using hit

theorem projectedOr (board : b.h = K+2) (h : K+2 ≤ H) (par : H%2 = K%2)
    (v : ∀ i, b.ht i ≤ K) (space : ∃ i, b.ht i < K)
    (active : ∀ i, b.ht i < K → ¬ Four (play (ghost b K) i false) false ∧
        ∃ d, (play b i false).ht d < K ∧
          (Four (play (play b i false) d true) true ∨
            ProjectedWin (play (play b i false) d true) K H)) :
    ProjectedWin b K H := by
  refine projectedFinish board h par v space fun j f => ?_
  obtain ⟨safe,d,low,win⟩ := active j f
  exact ⟨safe,d,.inl low,win.imp_right fun z => ⟨low,z⟩⟩

theorem projected (board : b.h = K+2) (h : K+2 ≤ H) (par : H%2 = K%2)
    (v : ∀ i, b.ht i ≤ K) (space : ∃ i, b.ht i < K)
    (active : ∀ i, b.ht i < K → ¬ Four (play (ghost b K) i false) false ∧
      ∃ d, (play b i false).ht d < K ∧ ProjectedWin (play (play b i false) d true) K H) :
    ProjectedWin b K H := by
  refine projectedOr board h par v space fun j f => ?_
  obtain ⟨s,d,g,w⟩ := active j f
  exact ⟨s,d,g,.inr w⟩

end C4EvenTheory

/-! ## ProjectBits -/

/- A single shift of the occupancy mask identifies every file reaching
   the information limit. The bit for a ghost then lies directly above
   the previous top. K = 0 has its own all-floor mask. -/
namespace C4EvenTheory.Bits

def ghostRow (K h : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ghostRow K h n ||| 2 ^ ix h n K

def ghostExtra (w K h A : Nat) :=
  if K = 0 then ghostRow K h w else ghostRow K h w &&& (A <<< 1)

def ghostMask (K h B W : Nat) := B ||| ghostExtra 6 K h (B ||| W)

def ghostLock (K h A c : Nat) : Bool :=
  K == 0 || A.testBit (ix h c (K-1))

variable {w K B W : Nat} {b : Board w}

theorem ghostLock_ok (rep : Rep b B W) (size : b.h = K+2)
    (bound : ∀ i, b.ht i ≤ K) (c : Fin w) :
    ghostLock K b.h (B ||| W) c = true ↔ b.ht c = K := by
  have := bound c
  rw [ghostLock,Bool.or_eq_true,beq_iff_eq,rep.occ c _ (by omega)]
  omega

private theorem row_spec (K h w j : Nat) :
    (ghostRow K h w).testBit j = true ↔ ∃ c : Fin w, j = ix h c K := by
  induction w with
  | zero => simp [ghostRow]
  | succ w ih =>
    rw [ghostRow,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨c,h⟩|h)
      · exact ⟨c.castSucc,h⟩
      · exact ⟨Fin.last _,h.symm⟩
    · rintro ⟨c,h⟩
      by_cases e : c.val = w
      · right; rwa [e,eq_comm] at h
      · exact .inl ⟨⟨c,by omega⟩,h⟩

private theorem extra_spec (rep : Rep b B W) (size : b.h = K+2)
    (bound : ∀ i, b.ht i ≤ K) (j : Nat) :
    (ghostExtra w K b.h (B ||| W)).testBit j = true ↔
      ∃ c : Fin w, j = ix b.h c K ∧ b.ht c = K := by
  unfold ghostExtra
  split
  next z =>
    rw [row_spec]
    exact ⟨fun ⟨c,eq⟩ => ⟨c,eq,by have := bound c; omega⟩,fun ⟨c,eq,_⟩ => ⟨c,eq⟩⟩
  next pos =>
    rw [Nat.testBit_and,Bool.and_eq_true,row_spec,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    have previous (c : Fin w) :
        (B ||| W).testBit (ix b.h c K - 1) = true ↔ b.ht c = K := by
      rw [show ix b.h c K - 1 = ix b.h c (K-1) by unfold ix; omega,
        rep.occ c _ (by omega)]
      have := bound c
      omega
    constructor
    · rintro ⟨⟨c,rfl⟩,_,old⟩
      exact ⟨c,rfl,(previous c).mp old⟩
    · rintro ⟨c,rfl,old⟩
      exact ⟨⟨c,rfl⟩,by unfold ix; omega,(previous c).mpr old⟩

theorem ghostRep (rep : Rep b B W) (size : b.h = K+2) (bound : ∀ i, b.ht i ≤ K) :
    Rep (ghost b K) (B ||| ghostExtra w K b.h (B ||| W)) W := by
  have old (c : Fin w) (y : Nat) (f : y < b.ht c) :
      y < (ghost b K).ht c ∧ (ghost b K).stone c y = b.stone c y := by
    simp only [ghost,capped,ite_eq_left f]
    exact ⟨by split <;> omega,trivial⟩
  have new (c : Fin w) (y : Nat) (f : y < (ghost b K).ht c) (g : ¬ y < b.ht c) :
      y = K ∧ b.ht c = K ∧ (ghost b K).stone c y = false := by
    have e : y = K ∧ b.ht c = K := by
      simp only [ghost,capped] at f
      split at f <;> omega
    exact ⟨e.1,e.2,by simp [ghost,capped,e.1,e.2]⟩
  refine ⟨fun i => ?_,fun j => ?_,fun j => ?_⟩
  · have := bound i
    simp only [ghost,capped]
    split <;> omega
  · rw [Nat.testBit_or,Bool.or_eq_true,rep.black,extra_spec rep size bound]
    constructor
    · rintro (⟨c,y,eq,h,l,x⟩|⟨c,eq,f⟩)
      · exact ⟨c,y,eq,h,(old c y l).1,(old c y l).2.trans x⟩
      · exact ⟨c,K,eq,by change K < b.h; omega,by simp [ghost,capped,f],
          by simp [ghost,capped,f]⟩
    · rintro ⟨c,y,eq,h,l,x⟩
      by_cases e : y < b.ht c
      · exact .inl ⟨c,y,eq,h,e,(old c y e).2.symm.trans x⟩
      obtain ⟨rfl,t,_⟩ := new c y l e
      exact .inr ⟨c,eq,t⟩
  · rw [rep.white]
    constructor
    · rintro ⟨c,y,eq,h,l,x⟩
      exact ⟨c,y,eq,h,(old c y l).1,(old c y l).2.trans x⟩
    · rintro ⟨c,y,eq,h,l,x⟩
      by_cases e : y < b.ht c
      · exact ⟨c,y,eq,h,e,(old c y e).2.symm.trans x⟩
      exact Bool.noConfusion (((new c y l e).2.2).symm.trans x)

variable {b : Board 6} {i : Fin 6}

theorem ghostMask_ok (rep : Rep b B W) (size : b.h = K+2)
    (bound : ∀ i, b.ht i ≤ K) : Mask (ghost b K) false (ghostMask K b.h B W) :=
  (ghostRep rep size bound).black

theorem ghostAttack_ok (rep : Rep b B W) (size : b.h = K+2)
    (bound : ∀ i, b.ht i ≤ K) (free : b.ht i < K) :
    Mask (play (ghost b K) i false) false
      (ghostMask K b.h B W ||| landing b.h (B ||| W) i) := by
  have g : Rep (ghost b K) (ghostMask K b.h B W) W := ghostRep rep size bound
  have same : (ghost b K).ht i = b.ht i := by simp [ghost,capped,Nat.ne_of_lt free]
  have h : (ghost b K).h = b.h := rfl
  have leg : Free (ghost b K) i := by unfold Free; omega
  have land : landing (ghost b K).h (ghostMask K b.h B W ||| W) i =
      landing b.h (B ||| W) i := by rw [g.land,rep.land,same,h]
  rw [← land]
  exact (g.drop i leg false).black

theorem ghostSafe (rep : Rep b B W) (size : b.h = K+2) (bound : ∀ i, b.ht i ≤ K)
    (ok : four b.h (ghostMask K b.h B W) = false) : ¬ Four (ghost b K) false :=
  fun bad => Bool.noConfusion (ok.symm.trans ((four_iff (ghostMask_ok rep size bound)).mpr bad))

theorem ghostAttackSafe (rep : Rep b B W) (size : b.h = K+2) (bound : ∀ i, b.ht i ≤ K)
    (free : b.ht i < K)
    (ok : four b.h (ghostMask K b.h B W ||| landing b.h (B ||| W) i) = false) :
    ¬ Four (play (ghost b K) i false) false :=
  fun bad => Bool.noConfusion (ok.symm.trans
    ((four_iff (ghostAttack_ok rep size bound free)).mpr bad))

end C4EvenTheory.Bits

/-! ## ProjectFree -/

namespace C4EvenTheory
variable {w : Nat} {b q : Board w} {L : Fin w → Bool}

private theorem reverseEmpty (off : ∀ i, L i = false) (s : PassiveCover b L q) :
    Below q b := by
  refine ⟨s.low.height.symm,fun i => Nat.le_of_eq (s.unlocked (off i)),fun i y h => ?_⟩
  exact (s.low.agree i y (by rwa [s.unlocked (off i)] at h)).symm

private theorem liveEmpty (off : ∀ i, L i = false) (s : PassiveCover b L q)
    (live : Live b) : Live q := by
  have back := reverseEmpty off s
  obtain ⟨no,yes,i,free⟩ := live
  exact ⟨fun hit => no (back.four hit),fun hit => yes (back.four hit),
    i,(s.legal (off i)).mpr free⟩

/-- The colours outside the occupied part of a file may differ. Every
    legal move overwrites exactly the same first unoccupied cell. -/
theorem emptyCover {t : Bool} (off : ∀ i, L i = false) (win : WinFor t b)
    (s : PassiveCover b L q) : WinFor t q := by
  induction win generalizing q with
  | terminal hit safe =>
    exact .terminal (s.low.four hit) (fun f => safe ((reverseEmpty off s).four f))
  | black live _ ih =>
    exact .black (liveEmpty off s live) fun i f =>
      ih i ((s.legal (off i)).mp f) (s.active (off i) false)
  | white live i free _ ih =>
    exact .white (liveEmpty off s live) i ((s.legal (off i)).mpr free)
      (ih (s.active (off i) true))

theorem noLocksIff {K H : Nat} (size : b.h = K+2) (hi : b.h ≤ H)
    (free : ∀ c, b.ht c < K) : ProjectedWin b K H ↔ WinFor false (raise b H) := by
  have off (i : Fin w) : projectLocks b K i = false :=
    by simp [projectLocks,Nat.ne_of_lt (free i)]
  have ok : LockOK (raise b H) (projectLocks b K) := by
    intro i
    have := free i
    simp [off,raise]; omega
  exact ⟨fun g => g _ ok.start,fun win _ s => emptyCover off win s⟩

theorem noLocks {b : Board 6} {K H : Nat} (size : b.h = K+2) (hi : b.h ≤ H)
    (free : ∀ c, b.ht c < K) (win : WinFor false (raise b H)) : ProjectedWin b K H :=
  (noLocksIff size hi free).mpr win

end C4EvenTheory
