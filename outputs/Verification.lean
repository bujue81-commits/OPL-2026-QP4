import Splitting
import Amalgamation
import Alternation
import BranchSeparation
import Conjunction
import IntervalPatch
import LastGaps
import MaximalRows
import TwoBranches

/-!
Integration boundary. Here R is a parameter, not a definition of realizability.
The fields specify what must be extracted from programs for each proposed
reduction. In particular the maximal-row argument uses all Boolean matrices.
No instance of these interfaces for general oracle programs is assumed globally.
-/
namespace QP4.Classification
open FiniteCover FreeCoordinates BranchSeparation

structure PiInterfaces (R : Relation) : Prop where
  ii_afi : R .many [.i,.i] [.a,.f,.i] →
    ∃ η : Amalgamation.Input → Amalgamation.AFIMatrix,
      Nonempty (Amalgamation.Converters Amalgamation.CutoffsAgree Amalgamation.WitnessII
        (fun x w => Amalgamation.WitnessAFI (η x) w))
  afi_ife : R .many [.a,.f,.i] [.i,.f,.e] → Nonempty Cutoff.Conversion
  aea_ifi : R .many [.a,.e,.a] [.i,.f,.i] →
    ∃ D : FreeCoordinates.Matrix → Prop, D zeroMatrix ∧ (∀ n k t, D (oneSpike n k t)) ∧
      Nonempty (WitnessReduction IFITail D)
  ife_ii : R .many [.i,.f,.e] [.i,.i] → ∃ Y, Nonempty (Sparse.Marker.Converters Y)

structure Interfaces (R : Relation) : Prop where
  pi : PiInterfaces R
  ea_fafa : R .many [.e,.a] [.f,.a,.f,.a] →
    ∃ η : Amalgamation.Input → Amalgamation.BoundsMatrix,
      Nonempty (Amalgamation.Converters Amalgamation.BoundsAgree Amalgamation.WitnessEA
        (fun x w => Amalgamation.WitnessFAFA (η x) w))
  ia_eafa : R .many [.i,.a] [.e,.a,.f,.a] → ∃ η, Nonempty (Alternation.Converters η)
  afa_eia : R .many [.a,.f,.a] [.e,.i,.a] →
    ∃ D : FreeCoordinates.Matrix → Prop, D (streamMatrix zeroStreams) ∧
      (∀ n t b, D (streamMatrix (boundSpike n t b))) ∧
      Nonempty (BranchReduction FreeCoordinates.Matrix FreeCoordinates.Matrix AFAMatrixValid EIATest D MatrixAgree)
  aea_eifa : R .many [.a,.e,.a] [.e,.i,.f,.a] →
    ∃ D : FreeCoordinates.Matrix → Prop, D zeroMatrix ∧ (∀ n k t, D (oneSpike n k t)) ∧
      Nonempty (BranchReduction FreeCoordinates.Matrix BranchMatrix AEAValid EIFATest D MatrixAgree)
  faf_ff : R .many [.f,.a,.f] [.f,.f] →
    ∃ P, Nonempty (Interval.Maps Interval.FAF P Interval.FAFDomain)
  fia_fea : R .many [.f,.i,.a] [.f,.e,.a] →
    ∃ P, Nonempty (Interval.Maps Interval.FIA P Interval.FIADomain)
  eaea_faea : R .many [.e,.a,.e,.a] [.f,.a,.e,.a] →
    ∃ η, TwoBranches.MatrixLocal η ∧ Nonempty (TwoBranches.Converters η)
  fafa_fia : R .many [.f,.a,.f,.a] [.f,.i,.a] →
    ∃ P, Nonempty (LastGaps.Local .bound P)
  faea_fifa : R .many [.f,.a,.e,.a] [.f,.i,.f,.a] →
    ∃ P, Nonempty (LastGaps.Local .choice P)

variable {R : Relation}

theorem PiInterfaces.obstructions (h : PiInterfaces R) : PiInputs R where
  not_II_AFI r := (h.ii_afi r).elim Amalgamation.ii_not_le_afi
  not_AFI_IFE r := Cutoff.AFI_not_IFE (h.afi_ife r)
  not_AEA_IFI r := by
    obtain ⟨D,z,s,v⟩ := h.aea_ifi r
    exact AEA_not_reduce_IFI D z s v
  not_IFE_II r := (h.ife_ii r).elim Sparse.Marker.ife_not_le_ii_maximal

theorem Interfaces.obstructions (h : Interfaces R) : Separations R where
  not_II_AFI := h.pi.obstructions.not_II_AFI
  not_AFI_IFE := h.pi.obstructions.not_AFI_IFE
  not_AEA_IFI := h.pi.obstructions.not_AEA_IFI
  not_IFE_II := h.pi.obstructions.not_IFE_II
  not_EA_FAFA r := (h.ea_fafa r).elim Amalgamation.ea_not_le_fafa
  not_IA_EAFA r := (h.ia_eafa r).elim Alternation.ia_not_le_eafa
  not_AFA_EIA r := by
    obtain ⟨D,z,s,v⟩ := h.afa_eia r
    exact AFA_not_reduce_EIA_matrix D z s v
  not_AEA_EIFA r := by
    obtain ⟨D,z,s,v⟩ := h.aea_eifa r
    exact AEA_not_reduce_EIFA D z s v
  not_FAF_FF r := (h.faf_ff r).elim Interval.faf_not_ff
  not_FIA_FEA r := (h.fia_fea r).elim Interval.fia_not_fea
  not_EAEA_FAEA r := by
    obtain ⟨η,l,v⟩ := h.eaea_faea r
    exact TwoBranches.eaea_not_le_faea η l v
  not_FAFA_FIA r := (h.fafa_fia r).elim LastGaps.fafa_not_fia
  not_FAEA_FIFA r := (h.faea_fifa r).elim LastGaps.faea_not_fifa

theorem counts_from_interfaces (rules : RuleModel R) (h : Interfaces R) :
    HasExactly (Degrees rules .many .sigma) 13 ∧
    HasExactly (Degrees rules .many .pi) 6 ∧
    HasExactly (Degrees rules .di .sigma) 17 :=
  classification rules h.obstructions

end QP4.Classification

#print axioms QP4.Algebra.exact_rule_counts
#print axioms QP4.Algebra.rule_test_all
#print axioms QP4.Algebra.pi_di_rule_count
#print axioms QP4.Algebra.split_table
#print axioms QP4.Classification.counts_from_interfaces
