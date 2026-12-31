module

public import GLNMatrixAdapter
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section


/-! Direct quantitative strengthening of GLN's
GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/Expansion.lean
at commit 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
Definitions and expansion construction adapted from lines 11, 16, 25–27,
78–82, and 141–166. -/
noncomputable section
namespace Nightfall.GLN
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker
abbrev Pol (K : Type) [Field K] := AddMonoidAlgebra K ℝ

def HasLogSizeLe {K : Type} [Field K] (v : AbsoluteValue K ℝ) (κ r : ℝ) (x : K) : Prop :=
  x ≠ 0 → κ * log (v x) ≤ r

lemma HasLogSizeLe.mul {K : Type} [Field K] {v : AbsoluteValue K ℝ} {κ r r' : ℝ}
    {x y : K} (h : HasLogSizeLe v κ r x) (h' : HasLogSizeLe v κ r' y) :
    HasLogSizeLe v κ (r + r') (x*y) := fun h0 => by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h0
  rw [map_mul, Real.log_mul (v.ne_zero a) (v.ne_zero b)]
  linarith [h a, h' b]

def HasBoundedExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H d : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp d ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp d ∧ ∀ f ∈ F, 𝒩 (e i - r) f

/-- The original GLN bounded-expansion tensor consumer, with explicit asymmetric cutoffs. -/
theorem HasBoundedExpansion.kronecker_asymmetric
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasBoundedExpansion v κ (4 * H) d 𝒩 T →
    HasBoundedExpansion v κ (10 * H) d 𝒩' T' →
    1 ≤ H → d ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → BddMatrix (exp H) f) →
    (∀ y f, 𝒩' y f → BddMatrix (exp H) f) →
    HasBoundedExpansion v κ H (d + d)
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by
  classical
  rintro ⟨I, _, e, S, hI, hT, h⟩ ⟨I', _, e', S', hI', hT', h'⟩ hH hd c c' b b'
  refine ⟨I × I', inferInstance, fun i => e i.1 + e' i.2, fun i => S i.1 ⊗ₖ S' i.2, ?_,
    fun a b => ?_, fun i => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]; gcongr
  · simp [hT, hT', Finset.sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1
  obtain ⟨r', F', g1, g2, g3, g4⟩ := h' i.2
  have h2' : NearMatrix ((exp H)^4) F (S i.1) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using h2
  have g2' : NearMatrix ((exp H)^10) F' (S' i.2) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using g2
  refine ⟨r + r', .image₂ (· ⊗ₖ ·) F F', fun _ _ => (h1 _ _).mul (g1 _ _),
    near_kronecker_asymmetric (by linarith [Real.add_one_le_exp H]) c c'
      (h3.trans (by gcongr)) (g3.trans (by gcongr))
      (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
      (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2' g2', ?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_, _, _, _, h4 f hf, g4 f' hf', by ring, rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul, Real.exp_add]; gcongr

theorem HasBoundedExpansion.mono_cutoff
    {K α β : Type} [Field K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H H' d : ℝ} {𝒩 : ℝ → Matrix α β ℤ → Prop}
    {T : Matrix α β (Pol K)} (h : HasBoundedExpansion v κ H d 𝒩 T) (hH : H' ≤ H) :
    HasBoundedExpansion v κ H' d 𝒩 T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI, hT, fun i => ?_⟩
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  exact ⟨r, F, h1, fun ℓ hℓ hAnn => h2 ℓ (fun a b => (hℓ a b).trans (Real.exp_le_exp.mpr hH)) hAnn, h3, h4⟩

/-- Explicit symmetric witness 10 for the original GLN consumer. -/
theorem HasBoundedExpansion.kronecker_10
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    (h : HasBoundedExpansion v κ (10 * H) d 𝒩 T)
    (h' : HasBoundedExpansion v κ (10 * H) d 𝒩' T')
    (hH : 1 ≤ H) (hd : d ≤ H) (hc : card (α × β) ≤ exp H) (hc' : card (α' × β') ≤ exp H)
    (b : ∀ y f, 𝒩 y f → BddMatrix (exp H) f) (b' : ∀ y f, 𝒩' y f → BddMatrix (exp H) f) :
    HasBoundedExpansion v κ H (d + d)
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') :=
  HasBoundedExpansion.kronecker_asymmetric (h.mono_cutoff (by linarith)) h' hH hd hc hc' b b'

#print axioms Nightfall.GLN.HasBoundedExpansion.kronecker_asymmetric
#print axioms Nightfall.GLN.HasBoundedExpansion.kronecker_10
end Nightfall.GLN
