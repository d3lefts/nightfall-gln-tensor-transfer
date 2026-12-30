module
public import MatchedCoefficient
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Finset
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker
open scoped BigOperators

/-- The distinct-exponent hypothesis is provided by GLN's coefficient-support
construction (the same representation used in Each.built). -/
theorem HasInjectiveExpansion.of_support
    {K α β : Type} [Field K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H t s : ℝ} {N : ℝ → Matrix α β ℤ → Prop} {T : Matrix α β (Pol K)}
    (D : Finset ℝ) (hD : (D.card:ℝ) ≤ exp t)
    (hsupp : ∀ i j, (T i j).coeff.support ⊆ D)
    (hcoeff : ∀ e ∈ D, ∃ r F, (∀ a b, HasLogSizeLe v κ r ((T a b).coeff e)) ∧
      NearMatrix (exp H) F (T.map (·.coeff e)) ∧ F.card ≤ exp s ∧ ∀ f ∈ F, N (e-r) f) :
    HasInjectiveExpansion v κ H t s N T := by
  classical
  refine ⟨D, inferInstance, Subtype.val, fun e => T.map (·.coeff e.val),
      Subtype.val_injective, by simpa using hD, ?_, ?_⟩
  · intro a b
    have hh : ∑ e ∈ (T a b).coeff.support, single e ((T a b).coeff e) = T a b :=
      AddMonoidAlgebra.sum_coeff_single (T a b)
    change T a b = ∑ e : D, single e.val ((T a b).coeff e.val)
    calc
      T a b = ∑ e ∈ (T a b).coeff.support, single e ((T a b).coeff e) := hh.symm
      _ = ∑ e ∈ D, single e ((T a b).coeff e) := by
        apply sum_subset (hsupp a b)
        intro e he hne
        rw [Finsupp.notMem_support_iff.mp hne,AddMonoidAlgebra.single_zero]
      _ = ∑ e : D, single e.val ((T a b).coeff e.val) :=
        (Finset.sum_coe_sort D (fun e : ℝ => single e ((T a b).coeff e))).symm
  · intro e
    simpa using hcoeff e.val e.property

#print axioms HasInjectiveExpansion.of_support
end Nightfall.GLN
