import Std

/-!
Section 3.3. Late failures of scalar target fields can be excluded at
a limit by a single finite observation. We use only explicit convergent
families of inputs, so all source instances used can be computable.
-/
namespace QP4.Interval

abbrev X := Nat → Nat → Nat → Bool
abbrev W := Nat × (Nat → Nat → Nat)
abbrev Answer := Nat × (Nat → Nat)
abbrev Source := X → W → Prop
abbrev Field := X → Nat → Nat → Prop

def Near (x y : X) (N : Nat) := ∀ n i t, i < N → t < N → x n i t = y n i t
def Match (w v : W) (N : Nat) := w.1 = v.1 ∧ ∀ n i, i < N → w.2 n i = v.2 n i
def Same (a b : Answer) (N : Nat) := a.1 = b.1 ∧ ∀ j, j < N → a.2 j = b.2 j
def Good (P : Field) (x : X) (a : Answer) := ∀ j, a.1 ≤ j → P x j (a.2 j)

/-- P is the pullback of the target test along the instance map. -/
structure Maps (S : Source) (P : Field) (D : X → Prop) where
  U : X → W → Answer
  V : X → Answer → W
  fwd : ∀ x w, D x → S x w → Good P x (U x w)
  rev : ∀ x h, D x → Good P x h → S x (V x h)
  localU : ∀ x w, D x → S x w → ∀ L, ∃ N, ∀ y v, D y → S y v →
    Near x y N → Match w v N → Same (U x w) (U y v) L
  localV : ∀ x h, D x → Good P x h → ∃ N, ∀ y k, D y → Good P y k →
    Near x y N → Same h k N → (V x h).1 = (V y k).1
  closed : ∀ x j b, D x → (∀ N, ∃ y, D y ∧ Near x y N ∧ P y j b) → P x j b

def empty : X := fun _ _ _ => false

/-- At any chosen source block and after any finite observations, there
is a bad limit and compatible legal approximations, plus a spare witness. -/
structure Failure (S : Source) (D : X → Prop) where
  base : W
  start : S empty base
  inside : D empty
  spare : Nat → W
  legal : ∀ s, S empty (spare s)
  vary : ∀ s M, ∃ x, D x ∧ Near empty x M ∧ S x (spare s) ∧
    (∀ w, w.1 = s → ¬ S x w) ∧
    ∀ N, ∃ y v, D y ∧ Near empty y M ∧ Near x y N ∧ Match base v M ∧ S y v

theorem patch {S P D} (f : Failure S D) (r : Maps S P D) : False := by
  let a := r.U empty f.base
  have ha : Good P empty a := r.fwd empty f.base f.inside f.start
  let s := (r.V empty a).1
  let b := r.U empty (f.spare s)
  obtain ⟨N,hN⟩ := r.localV empty a f.inside ha
  let L := max N b.1
  obtain ⟨J,hJ⟩ := r.localU empty f.base f.inside f.start L
  obtain ⟨K,hK⟩ := r.localU empty (f.spare s) f.inside (f.legal s) 0
  let M := max N (max J K)
  obtain ⟨x,dx,hx,spare,bad,lim⟩ := f.vary s M
  have near (k) (hk : k ≤ M) : Near empty x k :=
    fun n i t hi ht => hx n i t (by omega) (by omega)
  let c := r.U x (f.spare s)
  have bc : b.1 = c.1 := (hK x _ dx spare (near K (by unfold M; omega))
    ⟨rfl,fun _ _ _ => rfl⟩).1
  let k : Answer := (a.1,fun j => if j < L then a.2 j else c.2 j)
  have ok : Good P x k := by
    intro j hj
    change a.1 ≤ j at hj
    by_cases h : j < L
    · simp only [k, if_pos h]
      apply r.closed x j _ dx
      intro t
      obtain ⟨y,v,dy,hy,hxy,mv,vy⟩ := lim t
      have jm : J ≤ M := by unfold M; omega
      have eq : Same a (r.U y v) L := hJ y v dy vy
        (fun n i u hi hu => hy n i u (by omega) (by omega))
        ⟨mv.1,fun n i hi => mv.2 n i (by omega)⟩
      refine ⟨y,dy,hxy,?_⟩
      rw [eq.2 j h]
      exact r.fwd y v dy vy j (eq.1 ▸ hj)
    · simp only [k,if_neg h]
      have late : c.1 ≤ j := by unfold L at h; omega
      exact r.fwd x _ dx spare j late
  have same : Same a k N :=
    ⟨rfl, fun j hj => (if_pos (show j < L by unfold L; omega)).symm⟩
  have hs : s = (r.V x k).1 := hN x k dx ok (near N (by unfold M; omega)) same
  exact bad _ hs.symm (r.rev _ _ dx ok)

def FAF : Source := fun x w => ∀ n, w.1 ≤ n → ∀ i t, w.2 n i ≤ t → x n i t = false
def FIA : Source := fun x w => ∀ n, w.1 ≤ n → ∀ i, i ≤ w.2 n i ∧ ∀ t, x n (w.2 n i) t = false

def row (s M : Nat) : X := fun n i _ => decide (n = s ∧ i = M)
def front (s M L : Nat) : X := fun n i t => decide (n = s ∧ i = M ∧ t < L)
def fan (s M : Nat) : X := fun n i _ => decide (n = s ∧ M ≤ i)
def band (s M L : Nat) : X := fun n i _ => decide (n = s ∧ M ≤ i ∧ i < L)

def FAFDomain (x : X) := x = empty ∨ (∃ s M, x = row s M) ∨ ∃ s M L, x = front s M L
def FIADomain (x : X) := x = empty ∨ (∃ s M, x = fan s M) ∨ ∃ s M L, x = band s M L

def fafFailure : Failure FAF FAFDomain where
  base := (0,fun _ _ => 0)
  start := fun _ _ _ _ _ => rfl
  inside := .inl rfl
  spare := fun s => (s+1,fun _ _ => 0)
  legal := fun _ _ _ _ _ _ => rfl
  vary := by
    intro s M
    refine ⟨row s M,.inr (.inl ⟨s,M,rfl⟩),?_,?_,?_,?_⟩
    · intro n i t hi _
      simp [empty,row,show i ≠ M by omega]
    · intro n hn i t _
      change s+1 ≤ n at hn
      simp [row,show n ≠ s by omega]
    · intro w hw h
      have hh := h s (by omega) M (w.2 s M) (Nat.le_refl _)
      simp [row] at hh
    · intro L
      refine ⟨front s M L,(0,fun _ i => if i = M then L else 0),
        .inr (.inr ⟨s,M,L,rfl⟩),?_,?_,⟨rfl,?_⟩,?_⟩
      · intro n i t hi _
        simp [empty,front,show i ≠ M by omega]
      · intro n i t _ ht
        simp [row,front,ht]
      · intro n i hi
        simp [show i ≠ M by omega]
      · intro n _ i t ht
        by_cases h : i = M
        · simp [h] at ht
          simp [front,Nat.not_lt_of_ge ht]
        · simp [front,h]

def fiaFailure : Failure FIA FIADomain where
  base := (0,fun _ i => i)
  start := fun _ _ _ => ⟨Nat.le_refl _,fun _ => rfl⟩
  inside := .inl rfl
  spare := fun s => (s+1,fun _ i => i)
  legal := fun _ _ _ _ => ⟨Nat.le_refl _,fun _ => rfl⟩
  vary := by
    intro s M
    refine ⟨fan s M,.inr (.inl ⟨s,M,rfl⟩),?_,?_,?_,?_⟩
    · intro n i t hi _
      simp [empty,fan,Nat.not_le_of_lt hi]
    · intro n hn i
      change s+1 ≤ n at hn
      exact ⟨Nat.le_refl _,fun _ => by simp [fan,show n ≠ s by omega]⟩
    · intro w hw h
      obtain ⟨le,hh⟩ := h s (by omega) M
      have hh' := hh 0
      simp [fan,le] at hh'
    · intro L
      let v : W := (0,fun _ i => if i < M then i else max i L)
      refine ⟨band s M L,v,.inr (.inr ⟨s,M,L,rfl⟩),?_,?_,⟨rfl,?_⟩,?_⟩
      · intro n i t hi _
        simp [empty,band,Nat.not_le_of_lt hi]
      · intro n i t hi _
        simp [fan,band,hi]
      · intro n i hi
        simp [v,hi]
      · intro n _ i
        by_cases h : i < M
        · simp [v,h,band,Nat.not_le_of_lt h]
        · simp [v,h,band,Nat.not_lt_of_ge (Nat.le_max_right i L), Nat.le_max_left]

theorem faf_not_ff (P : Field) : ¬ Nonempty (Maps FAF P FAFDomain) :=
  fun h => h.elim (patch fafFailure)

theorem fia_not_fea (P : Field) : ¬ Nonempty (Maps FIA P FIADomain) :=
  fun h => h.elim (patch fiaFailure)

end QP4.Interval
