import MinorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators
open Finset
namespace Nightfall.GLN
open Robust
variable {κ K : Type*} [Fintype κ] [Field K] [CharZero K]

/-- Exact ordinary GLN determination is rationally saturated at the same
optimal-power cutoff as robust field detection. -/
theorem hull_exact_span (G : Finset (κ → ℤ)) (m H : ℝ) (U : κ → K)
    (hm : 1 ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (hH : minorCutoff m (Fintype.card κ - 1) ≤ H) :
    Fourier.Hull H G U ↔
      U ∈ Submodule.span K ((fun g : κ → ℤ => fun j => (g j : K)) '' (G : Set (κ → ℤ))) := by
  classical
  let W := Submodule.span K ((fun g : κ → ℤ => fun j => (g j : K)) '' (G : Set (κ → ℤ)))
  constructor
  · intro h
    have hrob := (robust_one_iff H G U).mpr h
    have he := (robustHull_exact_at_minorCutoff G m H 1 U hm hG hH).mp hrob
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W U).mp
    intro φ hφ
    let a : κ → K := fun i => φ ((Pi.basisFun K κ) i)
    have hrep (x : κ → K) : φ x = a ⬝ᵥ x := by
      calc
        φ x = φ (∑ i, ((Pi.basisFun K κ).repr x) i • (Pi.basisFun K κ) i) :=
          congrArg φ ((Pi.basisFun K κ).sum_repr x).symm
        _ = _ := by simp [a,dotProduct,mul_comm,smul_eq_mul]
    by_contra hn
    have hne : a ⬝ᵥ U ≠ 0 := by rw [← hrep]; exact hn
    have hcnt := he a hne
    unfold detectCount at hcnt
    obtain ⟨g,hg⟩ := card_pos.mp hcnt
    have hg' := mem_filter.mp hg
    apply hg'.2
    change a ⬝ᵥ (fun j => (g j : K)) = 0
    rw [← hrep]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_image_of_mem _ hg'.1))
  · intro h l hl hAnn
    let φ : (κ → K) →ₗ[K] K := {
      toFun := fun x => pair l x
      map_add' := fun x y => by simp [pair,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring }
    have hW : W ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro x ⟨g,hg,rfl⟩
      apply LinearMap.mem_ker.mpr
      change pair l (fun j => (g j : K)) = 0
      rw [← intEval_cast]
      exact_mod_cast hAnn g hg
    exact LinearMap.mem_ker.mp (hW h)

/-- This is the original GLN matrix definition, without a new abstract
predicate or a restriction on the entries of the target. -/
theorem nearMatrix_exact_span {α β : Type*} [Fintype α] [Fintype β]
    (F : Finset (Matrix α β ℤ)) (m H : ℝ) (T : Matrix α β K)
    (hm : 1 ≤ m) (hF : ∀ f ∈ F, BddMatrix m f)
    (hH : minorCutoff m (Fintype.card (α × β) - 1) ≤ H) :
    NearMatrix H F T ↔
      (fun p : α × β => T p.1 p.2) ∈
        Submodule.span K ((fun f : Matrix α β ℤ => fun p : α × β => (f p.1 p.2 : K)) ''
          (F : Set (Matrix α β ℤ))) := by
  classical
  rw [nearMatrix_iff_hull (Equiv.refl (α × β))]
  rw [hull_exact_span _ m H _ hm ?_ hH]
  · simp only [Finset.coe_image,Set.image_image,Function.comp_def,Equiv.refl_apply]
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact fun j => hF f hf j.1 j.2

#print axioms hull_exact_span
#print axioms nearMatrix_exact_span
end Nightfall.GLN
