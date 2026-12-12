import QuantifierPatterns

/-!
Finite conjunction and the positive AQ-to-IQ reduction, in QP4's witness model.
The numeric tuple operations are parameters. Instantiating them with computable
coding gives the corresponding effective witness operations.
-/

namespace QP4.Conjunction

structure TupleCode where
  encode : (n : Nat) → (Fin n → Nat) → Nat
  decode : (n : Nat) → Nat → Fin n → Nat
  decode_encode : ∀ n v i, decode n (encode n v) i = v i

structure PairCode where
  encode : Nat → Nat → Nat
  left : Nat → Nat
  right : Nat → Nat
  left_encode : ∀ a b, left (encode a b) = a
  right_encode : ∀ a b, right (encode a b) = b

private def encodeTuple (code : PairCode) : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, v => code.encode (v 0) (encodeTuple code n (fun i => v i.succ))

private def decodeTuple (code : PairCode) : (n : Nat) → Nat → Fin n → Nat
  | 0, _ => Fin.elim0
  | n + 1, a => Fin.cases (code.left a) (decodeTuple code n (code.right a))

def TupleCode.ofPair (code : PairCode) : TupleCode where
  encode := encodeTuple code
  decode := decodeTuple code
  decode_encode := by
    intro n
    induction n with
    | zero =>
      intro _ i
      exact Fin.elim0 i
    | succ n ih =>
      intro v i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [encodeTuple, decodeTuple, code.left_encode]
      · simp [encodeTuple, decodeTuple, code.right_encode, ih]

private theorem noI_tail {q : Q} {p : Pattern} (h : Q.i ∉ q :: p) : Q.i ∉ p :=
  fun hx => h (List.mem_cons_of_mem q hx)

def maxCutoff : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, k => max (k 0) (maxCutoff n (fun i => k i.succ))

theorem le_maxCutoff (n : Nat) (k : Fin n → Nat) (i : Fin n) : k i ≤ maxCutoff n k := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (fun v => k v.succ) j) (Nat.le_max_right _ _)

/-- At existential levels the common coordinate codes one coordinate per
conjunct. At universal levels all conjuncts use the same coordinate. -/
def combineMatrix (code : TupleCode) (n : Nat) :
    Pattern → (Fin n → Matrix) → Matrix
  | [], xs => fun t => ∀ i, xs i t
  | .e :: p, xs => fun
    | [] => False
    | a :: t => combineMatrix code n p (fun i s => xs i (code.decode n a i :: s)) t
  | .a :: p, xs => fun
    | [] => False
    | a :: t => combineMatrix code n p (fun i s => xs i (a :: s)) t
  | .f :: p, xs => fun
    | [] => False
    | a :: t => combineMatrix code n p (fun i s => xs i (a :: s)) t
  | .i :: _, _ => fun _ => False

private def decideFinAll : (n : Nat) → (P : Fin n → Prop) →
    (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, tests =>
    match tests 0 with
    | isFalse h => isFalse (fun hall => h (hall 0))
    | isTrue h =>
      match decideFinAll n (fun i => P i.succ) (fun i => tests i.succ) with
      | isFalse htail => isFalse (fun hall => htail (fun i => hall i.succ))
      | isTrue htail => isTrue (fun i => Fin.cases h htail i)

/-- Atomic decisions for the combined instance use finitely many atomic
decisions from the original matrices. -/
def combineMatrixDecision (code : TupleCode) (n : Nat) :
    (p : Pattern) → (xs : Fin n → Matrix) → (∀ i t, Decidable (xs i t)) →
      (t : List Nat) → Decidable (combineMatrix code n p xs t)
  | [], xs, tests, t => decideFinAll n (fun i => xs i t) (fun i => tests i t)
  | .e :: p, xs, tests, a :: t =>
    combineMatrixDecision code n p (fun i s => xs i (code.decode n a i :: s))
      (fun i s => tests i (code.decode n a i :: s)) t
  | .a :: p, xs, tests, a :: t =>
    combineMatrixDecision code n p (fun i s => xs i (a :: s)) (fun i s => tests i (a :: s)) t
  | .f :: p, xs, tests, a :: t =>
    combineMatrixDecision code n p (fun i s => xs i (a :: s)) (fun i s => tests i (a :: s)) t
  | .i :: _, _, _, _ => isFalse id
  | .e :: _, _, _, [] => isFalse id
  | .a :: _, _, _, [] => isFalse id
  | .f :: _, _, _, [] => isFalse id

def combineWitness (code : TupleCode) (n : Nat) :
    (p : Pattern) → Q.i ∉ p → (Fin n → Witness p) → Witness p
  | [], _, _ => ()
  | .e :: p, h, ws =>
    (code.encode n (fun i => (ws i).1),
      combineWitness code n p (noI_tail h) (fun i => (ws i).2))
  | .a :: p, h, ws =>
    fun a => combineWitness code n p (noI_tail h) (fun i => ws i a)
  | .f :: p, h, ws =>
    (maxCutoff n (fun i => (ws i).1),
      fun a => combineWitness code n p (noI_tail h) (fun i => (ws i).2 a))
  | .i :: _, h, _ => False.elim (h (by simp))

def projectWitness (code : TupleCode) (n : Nat) :
    (p : Pattern) → Q.i ∉ p → Witness p → Fin n → Witness p
  | [], _, _, _ => ()
  | .e :: p, h, w, i =>
    (code.decode n w.1 i, projectWitness code n p (noI_tail h) w.2 i)
  | .a :: p, h, w, i =>
    fun a => projectWitness code n p (noI_tail h) (w a) i
  | .f :: p, h, w, i =>
    (w.1, fun a => projectWitness code n p (noI_tail h) (w.2 a) i)
  | .i :: _, h, _, _ => False.elim (h (by simp))

theorem combine_valid (code : TupleCode) (n : Nat) (p : Pattern) (hi : Q.i ∉ p)
    (xs : Fin n → Matrix) (ws : Fin n → Witness p)
    (h : ∀ i, Valid p (xs i) (ws i)) :
    Valid p (combineMatrix code n p xs) (combineWitness code n p hi ws) := by
  induction p generalizing xs with
  | nil => exact h
  | cons q p ih =>
    cases q with
    | e =>
      have hp := ih (noI_tail hi) (fun i t => xs i ((ws i).1 :: t)) (fun i => (ws i).2) h
      simpa only [combineMatrix, combineWitness, Valid, code.decode_encode] using hp
    | a =>
      intro a
      exact ih (noI_tail hi) (fun i t => xs i (a :: t)) (fun i => ws i a) (fun i => h i a)
    | f =>
      intro a ha
      exact ih (noI_tail hi) (fun i t => xs i (a :: t)) (fun i => (ws i).2 a)
        (fun i => h i a (Nat.le_trans (le_maxCutoff n (fun j => (ws j).1) i) ha))
    | i => exact False.elim (hi (by simp))

theorem project_valid (code : TupleCode) (n : Nat) (p : Pattern) (hi : Q.i ∉ p)
    (xs : Fin n → Matrix) (w : Witness p)
    (h : Valid p (combineMatrix code n p xs) w) (i : Fin n) :
    Valid p (xs i) (projectWitness code n p hi w i) := by
  induction p generalizing xs with
  | nil => exact h i
  | cons q p ih =>
    cases q with
    | e => exact ih (noI_tail hi) (fun j t => xs j (code.decode n w.1 j :: t)) w.2 h
    | a =>
      intro a
      exact ih (noI_tail hi) (fun j t => xs j (a :: t)) (w a) (h a)
    | f =>
      intro a ha
      exact ih (noI_tail hi) (fun j t => xs j (a :: t)) (w.2 a) (h a ha)
    | i => exact False.elim (hi (by simp))

/-- Target row n is the conjunction of source rows 0 through n. -/
def prefixMatrix (code : TupleCode) (p : Pattern) (x : Matrix) : Matrix
  | [] => False
  | n :: t => combineMatrix code (n + 1) p (fun i s => x (i.val :: s)) t

def prefixMatrixDecision (code : TupleCode) (p : Pattern) (x : Matrix)
    (test : ∀ t, Decidable (x t)) : (t : List Nat) → Decidable (prefixMatrix code p x t)
  | [] => isFalse id
  | n :: t => combineMatrixDecision code (n + 1) p (fun i s => x (i.val :: s))
      (fun i s => test (i.val :: s)) t

def forwardWitness (code : TupleCode) (p : Pattern) (hi : Q.i ∉ p)
    (w : Witness (.a :: p)) : Witness (.i :: p) :=
  fun d => (d, combineWitness code (d + 1) p hi (fun i => w i.val))

def backwardWitness (code : TupleCode) (p : Pattern) (hi : Q.i ∉ p)
    (w : Witness (.i :: p)) : Witness (.a :: p) :=
  fun i =>
    let answer := w i
    if h : i < answer.1 + 1 then
      projectWitness code (answer.1 + 1) p hi answer.2 ⟨i, h⟩
    else
      combineWitness code 0 p hi Fin.elim0

theorem forward_valid (code : TupleCode) (p : Pattern) (hi : Q.i ∉ p)
    (x : Matrix) (w : Witness (.a :: p)) (h : Valid (.a :: p) x w) :
    Valid (.i :: p) (prefixMatrix code p x) (forwardWitness code p hi w) := by
  intro d
  exact ⟨Nat.le_refl _, combine_valid code (d + 1) p hi
    (fun i s => x (i.val :: s)) (fun i => w i.val) (fun i => h i.val)⟩

theorem backward_valid (code : TupleCode) (p : Pattern) (hi : Q.i ∉ p)
    (x : Matrix) (w : Witness (.i :: p))
    (h : Valid (.i :: p) (prefixMatrix code p x) w) :
    Valid (.a :: p) x (backwardWitness code p hi w) := by
  intro i
  have hb : i < (w i).1 + 1 := Nat.lt_succ_of_le (h i).1
  have hw := project_valid code ((w i).1 + 1) p hi
    (fun j s => x (j.val :: s)) (w i).2 (h i).2 ⟨i, hb⟩
  simpa only [backwardWitness, dif_pos hb] using hw

theorem witnessTruth_iff (code : TupleCode) (p : Pattern) (hi : Q.i ∉ p) (x : Matrix) :
    (∃ w, Valid (.a :: p) x w) ↔ (∃ w, Valid (.i :: p) (prefixMatrix code p x) w) := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, forward_valid code p hi x w h⟩
  · rintro ⟨w, h⟩
    exact ⟨_, backward_valid code p hi x w h⟩

/-- The classical truth predicate of a pattern, kept separate from Valid. -/
def Holds : Pattern → Matrix → Prop
  | [], x => x []
  | .e :: p, x => ∃ a, Holds p (fun t => x (a :: t))
  | .a :: p, x => ∀ a, Holds p (fun t => x (a :: t))
  | .i :: p, x => ∀ d, ∃ a, d ≤ a ∧ Holds p (fun t => x (a :: t))
  | .f :: p, x => ∃ b, ∀ a, b ≤ a → Holds p (fun t => x (a :: t))

private theorem finiteChoice {n : Nat} (P : Fin n → Nat → Prop)
    (h : ∀ i, ∃ a, P i a) : ∃ v : Fin n → Nat, ∀ i, P i (v i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨v, hv⟩ := ih (fun i b => P i.succ b) (fun i => h i.succ)
    exact ⟨Fin.cases a v, fun i => Fin.cases ha (fun j => hv j) i⟩

theorem combine_truth_iff (code : TupleCode) (n : Nat) (p : Pattern) (hi : Q.i ∉ p)
    (xs : Fin n → Matrix) :
    Holds p (combineMatrix code n p xs) ↔ ∀ i, Holds p (xs i) := by
  induction p generalizing xs with
  | nil => rfl
  | cons q p ih =>
    cases q with
    | e =>
      change (∃ a, Holds p (combineMatrix code n p
        (fun j t => xs j (code.decode n a j :: t)))) ↔
          ∀ i, ∃ a, Holds p (fun t => xs i (a :: t))
      constructor
      · rintro ⟨a, ha⟩ i
        exact ⟨code.decode n a i,
          (ih (noI_tail hi) (fun j t => xs j (code.decode n a j :: t))).mp ha i⟩
      · intro h
        obtain ⟨v, hv⟩ := finiteChoice (fun i a => Holds p (fun t => xs i (a :: t))) h
        refine ⟨code.encode n v,
          (ih (noI_tail hi) (fun j t => xs j (code.decode n (code.encode n v) j :: t))).mpr ?_⟩
        intro i
        simpa only [code.decode_encode] using hv i
    | a =>
      change (∀ a, Holds p (combineMatrix code n p (fun j t => xs j (a :: t)))) ↔
        ∀ i a, Holds p (fun t => xs i (a :: t))
      constructor
      · intro h i a
        exact (ih (noI_tail hi) (fun j t => xs j (a :: t))).mp (h a) i
      · intro h a
        exact (ih (noI_tail hi) (fun j t => xs j (a :: t))).mpr (fun i => h i a)
    | f =>
      change (∃ b, ∀ a, b ≤ a →
        Holds p (combineMatrix code n p (fun j t => xs j (a :: t)))) ↔
          ∀ i, ∃ b, ∀ a, b ≤ a → Holds p (fun t => xs i (a :: t))
      constructor
      · rintro ⟨b, hb⟩ i
        exact ⟨b, fun a ha => (ih (noI_tail hi) (fun j t => xs j (a :: t))).mp (hb a ha) i⟩
      · intro h
        obtain ⟨v, hv⟩ := finiteChoice
          (fun i b => ∀ a, b ≤ a → Holds p (fun t => xs i (a :: t))) h
        refine ⟨maxCutoff n v, fun a ha => (ih (noI_tail hi) (fun j t => xs j (a :: t))).mpr ?_⟩
        exact fun i => hv i a (Nat.le_trans (le_maxCutoff n v i) ha)
    | i => exact False.elim (hi (by simp))

theorem truth_iff (code : TupleCode) (p : Pattern) (hi : Q.i ∉ p) (x : Matrix) :
    Holds (.a :: p) x ↔ Holds (.i :: p) (prefixMatrix code p x) := by
  change (∀ i, Holds p (fun s => x (i :: s))) ↔
    ∀ d, ∃ a, d ≤ a ∧ Holds p (combineMatrix code (a + 1) p (fun j s => x (j.val :: s)))
  constructor
  · intro h d
    exact ⟨d, Nat.le_refl _,
      (combine_truth_iff code (d + 1) p hi (fun j s => x (j.val :: s))).mpr (fun i => h i.val)⟩
  · intro h i
    obtain ⟨a, hia, ha⟩ := h i
    exact (combine_truth_iff code (a + 1) p hi (fun j s => x (j.val :: s))).mp ha
      ⟨i, Nat.lt_succ_of_le hia⟩

end QP4.Conjunction
