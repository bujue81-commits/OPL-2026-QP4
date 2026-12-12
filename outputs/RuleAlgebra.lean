import Classification

/-!
A finite ordered algebra separating the representatives. The table is
a proposed model, not a trusted search result. Lean checks its laws on
all states and then proves soundness by induction on arbitrary derivations.
In particular this proof does not bound the levels or length of intermediate
words. Only the syntactic calculus is classified here.
-/

namespace QP4.Algebra
open FiniteCover Classification

inductive State where
  | sunit
  | sA
  | sE
  | sF
  | sI
  | sAF
  | sEA
  | sEI
  | sFA
  | sFE
  | sFF
  | sFI
  | sIA
  | sII
  | sAEA
  | sAEI
  | sAFA
  | sAFE
  | sAFI
  | sEAF
  | sEIA
  | sFAF
  | sFEA
  | sFFA
  | sFIA
  | sIFA
  | sIFE
  | sIFI
  | sOverflow
  | sEAEA
  | sEAFA
  | sEIFA
  | sFAEA
  | sFAFA
  | sFIFA
  deriving DecidableEq

def states : List State :=
  [.sunit, .sA, .sE, .sF, .sI, .sAF, .sEA, .sEI, .sFA, .sFE, .sFF, .sFI, .sIA, .sII, .sAEA, .sAEI, .sAFA, .sAFE, .sAFI, .sEAF, .sEIA, .sFAF, .sFEA, .sFFA, .sFIA, .sIFA, .sIFE, .sIFI, .sOverflow, .sEAEA, .sEAFA, .sEIFA, .sFAEA, .sFAFA, .sFIFA]

theorem exhaustive (x : State) : x ∈ states := by
  cases x <;> decide

/-- The columns are a downset mask and the four left actions E, A, I, F. -/
def table : State → Nat × State × State × State × State
  | .sunit => (1, .sE, .sA, .sI, .sF)
  | .sA => (3, .sEA, .sA, .sIA, .sFA)
  | .sE => (5, .sE, .sI, .sI, .sFE)
  | .sF => (15, .sEA, .sAF, .sIA, .sFF)
  | .sI => (23, .sEI, .sI, .sII, .sFI)
  | .sAF => (63, .sEAF, .sAF, .sOverflow, .sFAF)
  | .sEA => (335, .sEA, .sAEA, .sAEA, .sFEA)
  | .sEI => (3039, .sEI, .sAEI, .sAEI, .sOverflow)
  | .sFA => (271, .sEA, .sAFA, .sIFA, .sFFA)
  | .sFE => (543, .sEI, .sAFE, .sIFE, .sOverflow)
  | .sFF => (1855, .sEAF, .sOverflow, .sOverflow, .sOverflow)
  | .sFI => (2847, .sEI, .sAFI, .sIFI, .sOverflow)
  | .sIA => (4479, .sEIA, .sAEA, .sOverflow, .sFIA)
  | .sII => (146431, .sOverflow, .sAEI, .sOverflow, .sOverflow)
  | .sAEA => (33640831, .sEAEA, .sAEA, .sOverflow, .sFAEA)
  | .sAEI => (235404287, .sOverflow, .sAEI, .sOverflow, .sOverflow)
  | .sAFA => (65855, .sEAFA, .sAFA, .sOverflow, .sFAFA)
  | .sAFE => (131647, .sOverflow, .sAFE, .sOverflow, .sOverflow)
  | .sAFI => (461631, .sOverflow, .sAFI, .sOverflow, .sOverflow)
  | .sEAF => (2625535, .sEAF, .sOverflow, .sOverflow, .sOverflow)
  | .sEIA => (3678207, .sEIA, .sOverflow, .sOverflow, .sOverflow)
  | .sFAF => (2101055, .sEAF, .sOverflow, .sOverflow, .sOverflow)
  | .sFEA => (46225279, .sEAEA, .sOverflow, .sOverflow, .sOverflow)
  | .sFFA => (8455999, .sEAFA, .sOverflow, .sOverflow, .sOverflow)
  | .sFIA => (65101695, .sEAEA, .sOverflow, .sOverflow, .sOverflow)
  | .sIFA => (33624447, .sEIFA, .sAEA, .sOverflow, .sFIFA)
  | .sIFE => (67255295, .sOverflow, .sAEI, .sOverflow, .sOverflow)
  | .sIFI => (235355135, .sOverflow, .sAEI, .sOverflow, .sOverflow)
  | .sOverflow => (34359738367, .sOverflow, .sOverflow, .sOverflow, .sOverflow)
  | .sEAEA => (33889542143, .sEAEA, .sOverflow, .sOverflow, .sOverflow)
  | .sEAFA => (9674756095, .sEAFA, .sOverflow, .sOverflow, .sOverflow)
  | .sEIFA => (11856846847, .sEIFA, .sOverflow, .sOverflow, .sOverflow)
  | .sFAEA => (30129872767, .sEAEA, .sOverflow, .sOverflow, .sOverflow)
  | .sFAFA => (8600489791, .sEAFA, .sOverflow, .sOverflow, .sOverflow)
  | .sFIFA => (25834905471, .sEAEA, .sOverflow, .sOverflow, .sOverflow)

def act : Q → State → State
  | .e, x => (table x).2.1
  | .a, x => (table x).2.2.1
  | .i, x => (table x).2.2.2.1
  | .f, x => (table x).2.2.2.2

def mask (x : State) := (table x).1

abbrev Sub (x y : State) := mask x &&& mask y = mask x

theorem subTrans {x y z : State} (h : Sub x y) (k : Sub y z) : Sub x z := by
  unfold Sub at *
  calc
    mask x &&& mask z = mask x &&& mask y &&& mask z := by rw [h]
    _ = mask x := by rw [Nat.and_assoc, k, h]

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem mono (q : Q) (x y : State) : Sub x y → Sub (act q x) (act q y) := by
  have hall : ∀ a ∈ states, ∀ b ∈ states, Sub a b → Sub (act q a) (act q b) := by
    cases q <;> decide
  exact hall x (exhaustive x) y (exhaustive y)

def eval : Pattern → State
  | [] => .sunit
  | q :: p => act q (eval p)

abbrev Comp (p q : Pattern) := Sub (eval p) (eval q)

theorem absorbStep {p q : Pattern} (h : Step p q) : Comp p q := by
  induction h with
  | under q _ ih => exact mono q _ _ ih
  | expandI p =>
    have h : ∀ a ∈ states, Sub (act .i a) (act .a (act .e a)) := by decide
    exact h _ (exhaustive (eval p))
  | expandF p =>
    have h : ∀ a ∈ states, Sub (act .f a) (act .e (act .a a)) := by decide
    exact h _ (exhaustive (eval p))
  | mergeE p =>
    have h : ∀ a ∈ states, Sub (act .e (act .e a)) (act .e a) := by decide
    exact h _ (exhaustive (eval p))
  | mergeA p =>
    have h : ∀ a ∈ states, Sub (act .a (act .a a)) (act .a a) := by decide
    exact h _ (exhaustive (eval p))
  | insert q p =>
    have h : ∀ a ∈ states, Sub a (act q a) := by cases q <;> decide
    exact h _ (exhaustive (eval p))

theorem absorb {p q : Pattern} (h : Absorbs p q) : Comp p q := by
  induction h with
  | refl p => exact Nat.and_self _
  | step h _ ih => exact subTrans (absorbStep h) ih

def Compare : Relation
  | .many, p, q => Comp p q
  | .di, p, q => Comp p q ∧ Comp (dual p) (dual q)

instance (m : Mode) (p q : Pattern) : Decidable (Compare m p q) := by
  cases m <;> unfold Compare <;> infer_instance

theorem repeatE (p : Pattern) : Comp (.e :: p) (.i :: p) := by
  have h : ∀ a ∈ states, Sub (act .e a) (act .i a) := by decide
  exact h _ (exhaustive (eval p))

theorem repeatA (p : Pattern) : Comp (.a :: p) (.f :: p) := by
  have h : ∀ a ∈ states, Sub (act .a a) (act .f a) := by decide
  exact h _ (exhaustive (eval p))

theorem primitives {m p q} (h : Primitive m p q) : Compare m p q := by
  cases h with
  | repeatE p => exact ⟨repeatE p, repeatA (dual p)⟩
  | repeatA p => exact ⟨repeatA p, repeatE (dual p)⟩
  | finiteConjunction p _ =>
    -- The model validates a stronger inequality. We use it only for
    -- the restricted rule; this is not a new semantic reduction.
    have h : ∀ a ∈ states, Sub (act .a a) (act .i a) := by decide
    exact h _ (exhaustive (eval p))
  | _ => decide

theorem liftLeft {p q : Pattern} (u : Pattern) (h : Comp p q) :
    Comp (u ++ p) (u ++ q) := by
  induction u with
  | nil => exact h
  | cons letter u ih => exact mono letter _ _ ih

def model : RuleModel Compare where
  refl m p := by
    cases m
    · exact Nat.and_self _
    · exact ⟨Nat.and_self _,Nat.and_self _⟩
  trans := by
    intro m p q r h k
    cases m
    · exact subTrans h k
    · exact ⟨subTrans h.1 k.1, subTrans h.2 k.2⟩
  absorbs := by
    intro m p q h
    cases m
    · exact absorb h
    · exact ⟨absorb h, absorb h.dual⟩
  underPrefix := by
    intro m p q u h
    cases m
    · exact liftLeft u h
    · refine ⟨liftLeft u h.1, ?_⟩
      simpa only [dual, List.map_append] using liftLeft (dual u) h.2
  dual := by
    intro p q h
    refine ⟨h.2, ?_⟩
    rw [dual_dual,dual_dual]
    exact h.1
  relax := fun h => h.1
  primitive := primitives

theorem calculus : RuleModel Derives :=
  ⟨.refl, .trans, .absorbs, .prefix, .dual, .relax, .primitive⟩

theorem barriers : Separations Derives := by
  constructor <;> intro h <;> exact (by decide : ¬ Compare .many _ _) (h.sound model)

/-- Unconditional sizes for mutual derivability in the rule calculus. -/
theorem exact_rule_counts :
    HasExactly (Degrees calculus .many .sigma) 13 ∧
    HasExactly (Degrees calculus .many .pi) 6 ∧
    HasExactly (Degrees calculus .di .sigma) 17 :=
  classification calculus barriers

end QP4.Algebra
