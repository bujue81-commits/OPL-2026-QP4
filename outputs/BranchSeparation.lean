import FreeCoordinates

namespace QP4.BranchSeparation

open QP4.FreeCoordinates

abbrev BranchWitness := Nat × Selector
abbrev BranchTest (Y : Type) := Y → Nat → Nat → Nat → Prop

def BranchValid {Y : Type} (P : BranchTest Y) (y : Y) (w : BranchWitness) : Prop :=
  ∀ d, d ≤ (w.2 d).1 ∧ P y w.1 (w.2 d).1 (w.2 d).2

def BranchAgree (w v : BranchWitness) (N : Nat) : Prop :=
  w.1 = v.1 ∧ SelectorAgree w.2 v.2 N

/-- Finite use is required only on the domain and on legal witnesses. -/
structure BranchReduction (X Y : Type) (sourceValid : X → Baire → Prop)
    (P : BranchTest Y) (domain : X → Prop) (sourceAgree : X → X → Nat → Prop) where
  instanceMap : X → Y
  forward : X → Baire → BranchWitness
  backward : X → BranchWitness → Baire
  forwardValid : ∀ x g, domain x → sourceValid x g →
    BranchValid P (instanceMap x) (forward x g)
  backwardValid : ∀ x w, domain x → BranchValid P (instanceMap x) w → sourceValid x (backward x w)
  branchUse : ∀ x g, domain x → sourceValid x g → ∃ N, ∀ x' g',
    domain x' → sourceValid x' g' → sourceAgree x x' N → Agree g g' N →
      (forward x g).1 = (forward x' g').1
  fieldUse : ∀ x g d, domain x → sourceValid x g → ∃ N, ∀ x' g',
    domain x' → sourceValid x' g' → sourceAgree x x' N → Agree g g' N →
      (forward x g).2 d = (forward x' g').2 d
  backwardUse : ∀ x w n, domain x → BranchValid P (instanceMap x) w → ∃ N, ∀ x' w',
    domain x' → BranchValid P (instanceMap x') w' → sourceAgree x x' N → BranchAgree w w' N →
      backward x w n = backward x' w' n

private def prefixFree (s : Nat) : Nat → Prop := fun i => s ≤ i
private def base : Baire := fun _ => 0

private def prefixMax (a : Nat → Nat) : Nat → Nat
  | 0 => a 0
  | n + 1 => max (prefixMax a n) (a (n + 1))

private theorem le_prefixMax (a : Nat → Nat) (i n : Nat) (hi : i ≤ n) :
    a i ≤ prefixMax a n := by
  induction n with
  | zero =>
      have he : i = 0 := by omega
      simp [he, prefixMax]
  | succ n ih =>
      by_cases he : i = n+1
      · subst i
        exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem fixedBranch {X Y : Type} {S : X → Baire → Prop} {P : BranchTest Y}
    {D : X → Prop} {A : X → X → Nat → Prop} (R : BranchReduction X Y S P D A)
    (x0 : X) (hx0 : D x0) (hv : ∀ g, S x0 g) (hA : ∀ N, A x0 x0 N) :
    ∃ s a, ∀ g, InCylinder (prefixFree s) base g → (R.forward x0 g).1 = a := by
  obtain ⟨s, hs⟩ := R.branchUse x0 base hx0 (hv base)
  refine ⟨s, (R.forward x0 base).1, ?_⟩
  intro g hg
  have ha : Agree base g s := by
    intro i hi
    exact (hg i (by simpa [prefixFree] using Nat.not_le_of_lt hi)).symm
  exact (hs x0 g hx0 (hv g) (hA s) ha).symm

private theorem outputMapFiniteUse {X Y : Type} {S : X → Baire → Prop} {P : BranchTest Y}
    {D : X → Prop} {A : X → X → Nat → Prop} (R : BranchReduction X Y S P D A)
    (x0 : X) (hx0 : D x0) (hv : ∀ g, S x0 g) (hA : ∀ N, A x0 x0 N) (s : Nat) :
    FiniteUse (prefixFree s) base (fun g d => ((R.forward x0 g).2 d).1) := by
  intro g _ d
  obtain ⟨N, hN⟩ := R.fieldUse x0 g d hx0 (hv g)
  refine ⟨N, ?_⟩
  intro g' _ ha
  exact congrArg Prod.fst (hN x0 g' hx0 (hv g') (hA N) ha)

private theorem outputMapUnbounded {X Y : Type} {S : X → Baire → Prop} {P : BranchTest Y}
    {D : X → Prop} {A : X → X → Nat → Prop} (R : BranchReduction X Y S P D A)
    (x0 : X) (hx0 : D x0) (hv : ∀ g, S x0 g) (s : Nat) :
    UnboundedOutput (prefixFree s) base (fun g d => ((R.forward x0 g).2 d).1) := by
  intro g _ B
  exact ⟨B+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (R.forwardValid x0 g hx0 (hv g) (B+1)).1⟩

abbrev Streams := Nat → Nat → Nat

def AFAValid (x : Streams) (g : Baire) : Prop := ∀ i t, x i t ≤ g i

def StreamsAgree (x y : Streams) (N : Nat) : Prop :=
  ∀ i t, i < N → t < N → x i t = y i t

def zeroStreams : Streams := fun _ _ => 0

def boundSpike (n t b : Nat) : Streams := fun i u => if i = n ∧ u = t then b+1 else 0

/-- The unused cutoff field is harmless: it neither enters nor restricts
the ordinary witness for the pattern `EIA`. -/
def EIATest : BranchTest Matrix := fun y a k _ => ∀ t, y a k t = false

theorem AFA_not_reduce_EIA (Domain : Streams → Prop) (zeroInside : Domain zeroStreams)
    (spikesInside : ∀ n t b, Domain (boundSpike n t b)) :
    ¬ Nonempty (BranchReduction Streams Matrix AFAValid EIATest Domain StreamsAgree) := by
  classical
  rintro ⟨R⟩
  let x0 := zeroStreams
  have hv (g : Baire) : AFAValid x0 g := fun _ _ => Nat.zero_le _
  have hself (N : Nat) : StreamsAgree x0 x0 N := fun _ _ _ _ => rfl
  obtain ⟨s, a, ha⟩ := fixedBranch R x0 zeroInside hv hself
  let T : Baire → Baire := fun g d => ((R.forward x0 g).2 d).1
  have hf : FiniteUse (prefixFree s) base T := outputMapFiniteUse R x0 zeroInside hv hself s
  have hu : UnboundedOutput (prefixFree s) base T := outputMapUnbounded R x0 zeroInside hv s
  obtain ⟨D, hD⟩ := eventualLarge (prefixFree s) base T hf hu
  let n := max D s
  have hn : ∀ d, ∃ k, d ≤ k ∧ Large (prefixFree s) base T n k := by
    intro d
    obtain ⟨k, hk, h⟩ := hD n (Nat.le_max_left _ _) (Nat.le_max_right _ _) d
    exact ⟨k, Nat.le_of_lt hk, h⟩
  let label : Nat → Nat := fun d => Classical.choose (hn d)
  have hl (d : Nat) : d ≤ label d ∧ Large (prefixFree s) base T n (label d) :=
    Classical.choose_spec (hn d)
  let h : BranchWitness := (a, fun d => (label d, 0))
  have hvalid : BranchValid EIATest (R.instanceMap x0) h := by
    intro d
    obtain ⟨g,j,hg,_,hj⟩ := (hl d).2 0
    have ht := (R.forwardValid x0 g zeroInside (hv g) j).2
    change EIATest (R.instanceMap x0) (R.forward x0 g).1 (T g j) _ at ht
    rw [ha g hg, hj] at ht
    exact ⟨(hl d).1, ht⟩
  let p := R.backward x0 h n
  obtain ⟨N,hN⟩ := R.backwardUse x0 h n zeroInside hvalid
  have hgen (d : Nat) : ∃ z : Baire × Nat, InCylinder (prefixFree s) base z.1 ∧
      p < z.1 n ∧ T z.1 z.2 = label d := by
    obtain ⟨g,j,hg,hb,hj⟩ := (hl d).2 p
    exact ⟨(g,j),hg,hb,hj⟩
  let gen : Nat → Baire × Nat := fun d => Classical.choose (hgen d)
  have hgen' (d) : InCylinder (prefixFree s) base (gen d).1 ∧
      p < (gen d).1 n ∧ T (gen d).1 (gen d).2 = label d := Classical.choose_spec (hgen d)
  let ba : Nat → Nat := fun d => Classical.choose (R.branchUse x0 (gen d).1 zeroInside (hv (gen d).1))
  let bf : Nat → Nat := fun d => Classical.choose (R.fieldUse x0 (gen d).1 (gen d).2 zeroInside (hv (gen d).1))
  let M := max N (max (prefixMax ba N) (prefixMax bf N))
  let x1 := boundSpike n M p
  have x1Inside : Domain x1 := spikesInside n M p
  have hagree (b) (hb : b ≤ M) : StreamsAgree x0 x1 b := by
    intro i t _ ht
    have hne : t ≠ M := by omega
    simp [x0, zeroStreams, x1, boundSpike, hne]
  have hsurv (d) : AFAValid x1 (gen d).1 := by
    intro i t
    by_cases hi : i = n
    · subst i
      have hh : p+1 ≤ (gen d).1 n := (hgen' d).2.1
      by_cases ht : t = M
      · simpa [x1, boundSpike, ht] using hh
      · simp [x1, boundSpike, ht]
    · simp [x1, boundSpike, hi]
  have hBranch (d) (hd : d ≤ N) : (R.forward x1 (gen d).1).1 = a := by
    have hbound := le_prefixMax ba d N hd
    have hb : ba d ≤ M := Nat.le_trans hbound
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hh := Classical.choose_spec (R.branchUse x0 (gen d).1 zeroInside (hv (gen d).1))
      x1 (gen d).1 x1Inside (hsurv d) (hagree (ba d) hb) (fun _ _ => rfl)
    exact hh.symm.trans (ha _ (hgen' d).1)
  have hrow (d) (hd : d ≤ N) : EIATest (R.instanceMap x1) a (label d) 0 := by
    have hbound := le_prefixMax bf d N hd
    have hb : bf d ≤ M := Nat.le_trans hbound
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have heq := Classical.choose_spec
      (R.fieldUse x0 (gen d).1 (gen d).2 zeroInside (hv (gen d).1))
      x1 (gen d).1 x1Inside (hsurv d) (hagree (bf d) hb) (fun _ _ => rfl)
    have ht := (R.forwardValid x1 (gen d).1 x1Inside (hsurv d) (gen d).2).2
    rw [hBranch d hd, ← heq] at ht
    change EIATest (R.instanceMap x1) a (T (gen d).1 (gen d).2) _ at ht
    rw [(hgen' d).2.2] at ht
    exact ht
  let h1 : BranchWitness := (a, fun d => if d < N then h.2 d else (R.forward x1 (gen 0).1).2 d)
  have h1valid : BranchValid EIATest (R.instanceMap x1) h1 := by
    intro d
    by_cases hd : d < N
    · have heq : h1.2 d = h.2 d := if_pos hd
      rw [heq]
      exact ⟨(hl d).1, hrow d (Nat.le_of_lt hd)⟩
    · have heq : h1.2 d = (R.forward x1 (gen 0).1).2 d := if_neg hd
      rw [heq]
      have ht := R.forwardValid x1 (gen 0).1 x1Inside (hsurv 0) d
      change d ≤ _ ∧ EIATest (R.instanceMap x1) a _ _
      rwa [hBranch 0 (Nat.zero_le N)] at ht
  have hh : BranchAgree h h1 N := ⟨rfl, fun d hd => (if_pos hd).symm⟩
  have heq := hN x1 h1 x1Inside h1valid (hagree N (Nat.le_max_left _ _)) hh
  have hbad := R.backwardValid x1 h1 x1Inside h1valid n M
  rw [← heq] at hbad
  change (if n = n ∧ M = M then p+1 else 0) ≤ p at hbad
  simp at hbad
  omega

/-- The literal Boolean-matrix witness for `AFA`. -/
def AFAMatrixValid (x : Matrix) (g : Baire) : Prop :=
  ∀ i j, g i ≤ j → ∀ t, x i j t = false

def streamMatrix (x : Streams) : Matrix := fun i j t => decide (j < x i t)

theorem afaMatrixValid_streamMatrix (x : Streams) (g : Baire) :
    AFAMatrixValid (streamMatrix x) g ↔ AFAValid x g := by
  constructor
  · intro h i t
    have ht := h i (g i) (Nat.le_refl _) t
    simpa [streamMatrix, Nat.not_lt] using ht
  · intro h i j hj t
    simp [streamMatrix, Nat.not_lt.mpr (Nat.le_trans (h i t) hj)]

/-- The bounded-stream argument applies to the usual threshold witness
in the literal Boolean-matrix presentation of `AFA`. -/
theorem AFA_not_reduce_EIA_matrix (Domain : Matrix → Prop)
    (zeroInside : Domain (streamMatrix zeroStreams))
    (spikesInside : ∀ n t b, Domain (streamMatrix (boundSpike n t b))) :
    ¬ Nonempty (BranchReduction Matrix Matrix AFAMatrixValid EIATest Domain MatrixAgree) := by
  rintro ⟨R⟩
  have agree {x y : Streams} {N : Nat} (h : StreamsAgree x y N) :
      MatrixAgree (streamMatrix x) (streamMatrix y) N := by
    intro i j t hi _ ht
    simp [streamMatrix, h i t hi ht]
  apply AFA_not_reduce_EIA (fun x => Domain (streamMatrix x)) zeroInside spikesInside
  refine ⟨⟨R.instanceMap ∘ streamMatrix, fun x => R.forward (streamMatrix x),
    fun x => R.backward (streamMatrix x), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x g hd hg
    exact R.forwardValid (streamMatrix x) g hd ((afaMatrixValid_streamMatrix x g).2 hg)
  · intro x w hd hw
    exact (afaMatrixValid_streamMatrix x _).1 (R.backwardValid (streamMatrix x) w hd hw)
  · intro x g hd hg
    obtain ⟨N, hN⟩ := R.branchUse (streamMatrix x) g hd ((afaMatrixValid_streamMatrix x g).2 hg)
    exact ⟨N, fun x' g' hd' hg' ha =>
      hN (streamMatrix x') g' hd' ((afaMatrixValid_streamMatrix x' g').2 hg') (agree ha)⟩
  · intro x g d hd hg
    obtain ⟨N, hN⟩ := R.fieldUse (streamMatrix x) g d hd ((afaMatrixValid_streamMatrix x g).2 hg)
    exact ⟨N, fun x' g' hd' hg' ha =>
      hN (streamMatrix x') g' hd' ((afaMatrixValid_streamMatrix x' g').2 hg') (agree ha)⟩
  · intro x w n hd hw
    obtain ⟨N, hN⟩ := R.backwardUse (streamMatrix x) w n hd hw
    exact ⟨N, fun x' w' hd' hw' ha => hN (streamMatrix x') w' hd' hw' (agree ha)⟩

private structure SplitGenerator where
  label : Nat
  left : Baire
  right : Baire
  leftPos : Nat
  rightPos : Nat

private theorem restrictMatrixAgree {x y : Matrix} {b N : Nat} (hb : b ≤ N)
    (h : MatrixAgree x y N) : MatrixAgree x y b := by
  intro i k t hi hk ht
  exact h i k t (Nat.lt_of_lt_of_le hi hb) (Nat.lt_of_lt_of_le hk hb) (Nat.lt_of_lt_of_le ht hb)

private theorem forwardPairUse {Y : Type} {P : BranchTest Y} {Domain : Matrix → Prop}
    (R : BranchReduction Matrix Y AEAValid P Domain MatrixAgree) (x : Matrix)
    (g : Baire) (j : Nat) (hx : Domain x) (hg : AEAValid x g) :
    ∃ b, ∀ x', Domain x' → AEAValid x' g → MatrixAgree x x' b →
      (R.forward x g).1 = (R.forward x' g).1 ∧
      (R.forward x g).2 j = (R.forward x' g).2 j := by
  obtain ⟨b₁, h₁⟩ := R.branchUse x g hx hg
  obtain ⟨b₂, h₂⟩ := R.fieldUse x g j hx hg
  refine ⟨max b₁ b₂, ?_⟩
  intro x' hx' hg' ha
  exact ⟨h₁ x' g hx' hg' (restrictMatrixAgree (Nat.le_max_left _ _) ha) (fun _ _ => rfl),
    h₂ x' g hx' hg' (restrictMatrixAgree (Nat.le_max_right _ _) ha) (fun _ _ => rfl)⟩

/-- A leading existential branch still permits the split-label argument when
the two generators are chosen in a cylinder on which that branch is fixed. -/
theorem AEA_not_reduce_upwardBranch {Y : Type} (P : BranchTest Y)
    (Domain : Matrix → Prop) (zeroInside : Domain zeroMatrix)
    (spikesInside : ∀ n k t, Domain (oneSpike n k t))
    (upward : ∀ y a k b c, P y a k b → b ≤ c → P y a k c) :
    ¬ Nonempty (BranchReduction Matrix Y AEAValid P Domain MatrixAgree) := by
  classical
  rintro ⟨R⟩
  let x0 := zeroMatrix
  have hv (g : Baire) : AEAValid x0 g := by intro i t; rfl
  have hself (N : Nat) : MatrixAgree x0 x0 N := fun _ _ _ _ _ _ => rfl
  obtain ⟨s, a, ha⟩ := fixedBranch R x0 zeroInside hv hself
  let T : Baire → Baire := fun g d => ((R.forward x0 g).2 d).1
  have hf : FiniteUse (prefixFree s) base T := outputMapFiniteUse R x0 zeroInside hv hself s
  have hu : UnboundedOutput (prefixFree s) base T := outputMapUnbounded R x0 zeroInside hv s
  obtain ⟨D, hD⟩ := eventualSplit (prefixFree s) base T hf hu
  let n := max D s
  have hsplit : ∀ d, ∃ z : SplitGenerator, d ≤ z.label ∧
      InCylinder (prefixFree s) base z.left ∧ InCylinder (prefixFree s) base z.right ∧
      z.left n ≠ z.right n ∧ T z.left z.leftPos = z.label ∧ T z.right z.rightPos = z.label := by
    intro d
    obtain ⟨k,hk,g,h,j,l,hg,hh,hdiff,hgk,hhk⟩ :=
      hD n (Nat.le_max_left _ _) (Nat.le_max_right _ _) d
    exact ⟨⟨k,g,h,j,l⟩,Nat.le_of_lt hk,hg,hh,hdiff,hgk,hhk⟩
  let z : Nat → SplitGenerator := fun d => Classical.choose (hsplit d)
  let lpair : Selector := fun d => (R.forward x0 (z d).left).2 (z d).leftPos
  let rpair : Selector := fun d => (R.forward x0 (z d).right).2 (z d).rightPos
  have zl (d) : InCylinder (prefixFree s) base (z d).left := (Classical.choose_spec (hsplit d)).2.1
  have zr (d) : InCylinder (prefixFree s) base (z d).right := (Classical.choose_spec (hsplit d)).2.2.1
  have zd (d) : (z d).left n ≠ (z d).right n := (Classical.choose_spec (hsplit d)).2.2.2.1
  have zk (d) : d ≤ (z d).label := (Classical.choose_spec (hsplit d)).1
  have lk (d) : (lpair d).1 = (z d).label := (Classical.choose_spec (hsplit d)).2.2.2.2.1
  have rk (d) : (rpair d).1 = (z d).label := (Classical.choose_spec (hsplit d)).2.2.2.2.2
  let h : BranchWitness := (a, fun d => ((z d).label, max (lpair d).2 (rpair d).2))
  have hvalid : BranchValid P (R.instanceMap x0) h := by
    intro d
    have ht : P (R.instanceMap x0) (R.forward x0 (z d).left).1 (lpair d).1 (lpair d).2 :=
      (R.forwardValid x0 (z d).left zeroInside (hv (z d).left) (z d).leftPos).2
    rw [ha _ (zl d), lk d] at ht
    exact ⟨zk d, upward _ _ _ _ _ ht (Nat.le_max_left _ _)⟩
  let p := R.backward x0 h n
  obtain ⟨N,hN⟩ := R.backwardUse x0 h n zeroInside hvalid
  let spare : Baire := fun i => if i = n then p + 1 else base i
  have spareCylinder : InCylinder (prefixFree s) base spare := by
    intro i hi
    have hne : i ≠ n := by
      intro he
      subst i
      exact hi (Nat.le_max_right _ _)
    simp [spare, hne]
  obtain ⟨bs,hs⟩ := R.branchUse x0 spare zeroInside (hv spare)
  let leftUse (d : Nat) := forwardPairUse R x0 (z d).left (z d).leftPos zeroInside (hv (z d).left)
  let rightUse (d : Nat) := forwardPairUse R x0 (z d).right (z d).rightPos zeroInside (hv (z d).right)
  let bl : Nat → Nat := fun d => Classical.choose (leftUse d)
  let br : Nat → Nat := fun d => Classical.choose (rightUse d)
  let M := max (max N bs) (max (prefixMax bl N) (prefixMax br N))
  let x1 := oneSpike n p M
  have x1Inside : Domain x1 := spikesInside n p M
  have hagree (b : Nat) (hb : b ≤ M) : MatrixAgree x0 x1 b := by
    intro i k t _ _ ht
    have hnM : t ≠ M := by omega
    simp [x0, zeroMatrix, x1, oneSpike, hnM]
  have survives (g : Baire) (hgp : g n ≠ p) : AEAValid x1 g := by
    intro i t
    by_cases hi : i = n
    · subst i
      simp [x1, oneSpike, hgp]
    · simp [x1, oneSpike, hi]
  have hspare : AEAValid x1 spare := survives spare (by simp [spare])
  have spareBranch : (R.forward x1 spare).1 = a := by
    have hb : bs ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    exact (hs x1 spare x1Inside hspare (hagree bs hb) (fun _ _ => rfl)).symm.trans (ha _ spareCylinder)
  let h1 : BranchWitness := (a, fun d => if d < N then h.2 d else (R.forward x1 spare).2 d)
  have h1valid : BranchValid P (R.instanceMap x1) h1 := by
    intro d
    by_cases hd : d < N
    · have hkeep : h1.2 d = h.2 d := if_pos hd
      rw [hkeep]
      refine ⟨zk d, ?_⟩
      by_cases hl : (z d).left n ≠ p
      · have hb : bl d ≤ M := Nat.le_trans (le_prefixMax bl d N (Nat.le_of_lt hd))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have hsurv := survives (z d).left hl
        obtain ⟨ha', hp'⟩ := Classical.choose_spec (leftUse d) x1 x1Inside hsurv (hagree (bl d) hb)
        have ht := (R.forwardValid x1 (z d).left x1Inside hsurv (z d).leftPos).2
        rw [← ha', ← hp', ha _ (zl d)] at ht
        change P (R.instanceMap x1) a (lpair d).1 (lpair d).2 at ht
        rw [lk d] at ht
        exact upward _ _ _ _ _ ht (Nat.le_max_left _ _)
      · have hr : (z d).right n ≠ p := by
          intro he
          exact zd d ((Classical.not_not.mp hl).trans he.symm)
        have hb : br d ≤ M := Nat.le_trans (le_prefixMax br d N (Nat.le_of_lt hd))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hsurv := survives (z d).right hr
        obtain ⟨ha', hp'⟩ := Classical.choose_spec (rightUse d) x1 x1Inside hsurv (hagree (br d) hb)
        have ht := (R.forwardValid x1 (z d).right x1Inside hsurv (z d).rightPos).2
        rw [← ha', ← hp', ha _ (zr d)] at ht
        change P (R.instanceMap x1) a (rpair d).1 (rpair d).2 at ht
        rw [rk d] at ht
        exact upward _ _ _ _ _ ht (Nat.le_max_right _ _)
    · have hkeep : h1.2 d = (R.forward x1 spare).2 d := if_neg hd
      rw [hkeep]
      have ht := R.forwardValid x1 spare x1Inside hspare d
      change d ≤ _ ∧ P (R.instanceMap x1) a _ _
      rwa [spareBranch] at ht
  have hback := hN x1 h1 x1Inside h1valid
    (hagree N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    ⟨rfl, fun _ hd => (if_pos hd).symm⟩
  have hbad := R.backwardValid x1 h1 x1Inside h1valid n M
  change x1 n (R.backward x1 h1 n) M = false at hbad
  rw [← hback] at hbad
  change x1 n p M = false at hbad
  simp [x1, oneSpike] at hbad

abbrev BranchMatrix := Nat → Nat → Nat → Nat → Bool

def EIFATest : BranchTest BranchMatrix := fun y a k b =>
  ∀ u, b ≤ u → ∀ t, y a k u t = false

theorem AEA_not_reduce_EIFA (Domain : Matrix → Prop) (zeroInside : Domain zeroMatrix)
    (spikesInside : ∀ n k t, Domain (oneSpike n k t)) :
    ¬ Nonempty (BranchReduction Matrix BranchMatrix AEAValid EIFATest Domain MatrixAgree) := by
  apply AEA_not_reduce_upwardBranch EIFATest Domain zeroInside spikesInside
  intro y a k b c h hbc u hcu t
  exact h u (Nat.le_trans hbc hcu) t

end QP4.BranchSeparation
