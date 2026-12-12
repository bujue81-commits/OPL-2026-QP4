import Std

/-!
The IA-to-EAFA amalgamation obstruction of §3.2.

The interface records only the local consequences of finite oracle queries
used in the proof. Correctness is required on the zero array and arrays with
one nonzero entry. No continuity assumption on the instance map is needed.
-/

namespace QP4.Alternation

abbrev Input := Nat → Nat → Bool
abbrev Target := Nat → Nat → Nat → Nat → Bool
abbrev Selector := Nat → Nat
abbrev Cutoffs := Nat × (Nat → Nat)

def IA (x : Input) (g : Selector) : Prop :=
  ∀ d, d ≤ g d ∧ ∀ t, x (g d) t = false

def EAFA (y : Target) (w : Cutoffs) : Prop :=
  ∀ i j t, w.2 i ≤ j → y w.1 i j t = false

def zero : Input := fun _ _ => false

def spike (k s : Nat) : Input :=
  fun n t => decide (n = k ∧ t = s)

def Domain (x : Input) : Prop := x = zero ∨ ∃ k s, x = spike k s

def Agree (bound : Nat) (g h : Nat → Nat) : Prop :=
  ∀ i, i < bound → g i = h i

/-- A bound on time coordinates suffices to preserve any finite matrix trace. -/
def InputAgree (bound : Nat) (x y : Input) : Prop :=
  ∀ i t, t < bound → x i t = y i t

def CutoffAgree (bound : Nat) (w v : Cutoffs) : Prop :=
  w.1 = v.1 ∧ Agree bound w.2 v.2

structure Converters (eta : Input → Target) where
  U : Input → Selector → Cutoffs
  V : Input → Cutoffs → Selector
  forward : ∀ x g, Domain x → IA x g → EAFA (eta x) (U x g)
  backward : ∀ x w, Domain x → EAFA (eta x) w → IA x (V x w)
  branchLocal : ∀ g, IA zero g → ∃ bound, ∀ h, IA zero h →
    Agree bound g h → (U zero g).1 = (U zero h).1
  forwardLocal : ∀ g, IA zero g → ∀ fields, ∃ bound, ∀ x,
    Domain x → IA x g → InputAgree bound zero x →
    CutoffAgree fields (U zero g) (U x g)
  backwardLocal : ∀ w, EAFA (eta zero) w → ∀ demand, ∃ bound, ∀ x w',
    Domain x → EAFA (eta x) w' → InputAgree bound zero x →
    CutoffAgree bound w w' → V zero w demand = V x w' demand

/-- The branch is fixed. An updated witness need only preserve its cutoffs
at the coordinates used by the reverse computation. -/
def merge (a : Nat) (w v : Cutoffs) : Cutoffs :=
  (a, fun i => max (w.2 i) (v.2 i))

theorem merge_valid_left (y : Target) (a : Nat) (w v : Cutoffs)
    (branch : w.1 = a) (valid : EAFA y w) : EAFA y (merge a w v) := by
  intro i j t cutoff
  change max (w.2 i) (v.2 i) ≤ j at cutoff
  change y a i j t = false
  rw [← branch]
  exact valid i j t (Nat.le_trans (Nat.le_max_left _ _) cutoff)

theorem merge_comm (a : Nat) (w v : Cutoffs) : merge a w v = merge a v w := by
  unfold merge
  exact congrArg (Prod.mk a) (funext (fun i => Nat.max_comm (w.2 i) (v.2 i)))

theorem merge_agree_left (a bound : Nat) (w w' other : Cutoffs)
    (h : CutoffAgree bound w w') :
    CutoffAgree bound (merge a w other) (merge a w' other) := by
  refine ⟨rfl, fun i hi => ?_⟩
  change max (w.2 i) (other.2 i) = max (w'.2 i) (other.2 i)
  rw [h.2 i hi]

def evenTail (initialBound : Nat) : Selector :=
  fun d => if d < initialBound then d else 2 * d

def oddTail (initialBound : Nat) : Selector :=
  fun d => if d < initialBound then d else 2 * d + 1

theorem evenTail_valid (initialBound : Nat) : IA zero (evenTail initialBound) := by
  intro d
  refine ⟨?_, fun _ => rfl⟩
  unfold evenTail
  split <;> omega

theorem oddTail_valid (initialBound : Nat) : IA zero (oddTail initialBound) := by
  intro d
  refine ⟨?_, fun _ => rfl⟩
  unfold oddTail
  split <;> omega

theorem avoids_one_tail (initialBound k : Nat) (hk : initialBound ≤ k) :
    (∀ d, evenTail initialBound d ≠ k) ∨ (∀ d, oddTail initialBound d ≠ k) := by
  by_cases parity : k % 2 = 0
  · right
    intro d hd
    unfold oddTail at hd
    split at hd <;> omega
  · left
    intro d hd
    unfold evenTail at hd
    split at hd <;> omega

theorem spike_agrees (bound k s : Nat) (hs : bound ≤ s) :
    InputAgree bound zero (spike k s) := by
  intro i t ht
  simp [zero, spike, show t ≠ s by omega]

theorem spike_preserves (k s : Nat) (g : Selector) (valid : IA zero g)
    (misses : ∀ d, g d ≠ k) : IA (spike k s) g := by
  intro d
  exact ⟨(valid d).1, fun t => by simp [spike, misses d]⟩

theorem ia_not_le_eafa (eta : Input → Target) : ¬ Nonempty (Converters eta) := by
  rintro ⟨cv⟩
  have identityValid : IA zero id := fun d => ⟨Nat.le_refl d, fun _ => rfl⟩
  obtain ⟨initialBound, branchStable⟩ := cv.branchLocal id identityValid
  let even := evenTail initialBound
  let odd := oddTail initialBound
  have evenValid : IA zero even := evenTail_valid initialBound
  have oddValid : IA zero odd := oddTail_valid initialBound
  let a := (cv.U zero id).1
  have evenBranch : (cv.U zero even).1 = a :=
    (branchStable even evenValid (fun d hd => (if_pos hd).symm)).symm
  have oddBranch : (cv.U zero odd).1 = a :=
    (branchStable odd oddValid (fun d hd => (if_pos hd).symm)).symm

  let base := merge a (cv.U zero even) (cv.U zero odd)
  have baseValid : EAFA (eta zero) base :=
    merge_valid_left _ a _ _ evenBranch (cv.forward zero even (.inl rfl) evenValid)
  let k := cv.V zero base initialBound
  have large : initialBound ≤ k := (cv.backward zero base (.inl rfl) baseValid initialBound).1
  obtain ⟨read, reverseStable⟩ := cv.backwardLocal base baseValid initialBound

  have reject (g : Selector) (other : Cutoffs) (valid : IA zero g)
      (branch : (cv.U zero g).1 = a) (misses : ∀ d, g d ≠ k)
      (hbase : base = merge a (cv.U zero g) other) : False := by
    obtain ⟨query, forwardStable⟩ := cv.forwardLocal g valid read
    let t := max read query
    let x := spike k t
    have dom : Domain x := .inr ⟨k, t, rfl⟩
    have sourceValid : IA x g := spike_preserves k t g valid misses
    have keeps : CutoffAgree read (cv.U zero g) (cv.U x g) :=
      forwardStable x dom sourceValid (spike_agrees query k t (Nat.le_max_right _ _))
    let updated := merge a (cv.U x g) other
    have updatedValid : EAFA (eta x) updated :=
      merge_valid_left _ a _ _ (keeps.1.symm.trans branch) (cv.forward x g dom sourceValid)
    have keepsMerged : CutoffAgree read base updated :=
      hbase ▸ merge_agree_left a read (cv.U zero g) (cv.U x g) other keeps
    have result : k = cv.V x updated initialBound :=
      reverseStable x updated dom updatedValid (spike_agrees read k t (Nat.le_max_left _ _))
        keepsMerged
    have zeroAtSpike := (cv.backward x updated dom updatedValid initialBound).2 t
    rw [← result] at zeroAtSpike
    change spike k t k t = false at zeroAtSpike
    simp [spike] at zeroAtSpike

  rcases avoids_one_tail initialBound k large with missesEven | missesOdd
  · exact reject even (cv.U zero odd) evenValid evenBranch missesEven rfl
  · exact reject odd (cv.U zero even) oddValid oddBranch missesOdd (merge_comm a _ _)

end QP4.Alternation
