module

public import BoundedExpansion
public import Mathlib.Algebra.MonoidAlgebra.Support

@[expose] public section


/-! Finite, heterogeneous product-formula transference, adapted from the
actual GLN consumer ProductFormula.lean at immutable source pin
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache-2.0).
The local budgets and dictionary cardinalities may differ across places.
-/
noncomputable section
namespace Nightfall.GLN
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

namespace HasLogSizeLe
variable {K J : Type} [Field K] {v : AbsoluteValue K ℝ} {κ r r' c : ℝ}

lemma zero' : HasLogSizeLe v κ r 0 := fun h => (h rfl).elim

lemma mono' {x : K} (h : HasLogSizeLe v κ r x) (hr : r ≤ r') :
    HasLogSizeLe v κ r' x := fun h0 => (h h0).trans hr

lemma sum' {s : Finset J} {f : J → K}
    (h : ∀ u ∈ s, HasLogSizeLe v κ r (f u)) (hκ : 0 ≤ κ) (hc : s.card ≤ exp c) :
    HasLogSizeLe v κ (r + κ * c) (∑ u ∈ s, f u) := fun h0 => by
  obtain ⟨w, hw, w0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨u, hu, hm⟩ := s.exists_max_image (fun u => v (f u)) ⟨w, hw⟩
  have u0 : 0 < v (f u) := (v.pos w0).trans_le (hm w hw)
  have h1 : v (∑ u ∈ s, f u) ≤ exp c * v (f u) :=
    (v.sum_le _ _).trans ((Finset.sum_le_sum hm).trans (by simp; gcongr))
  have h2 := Real.log_le_log (v.pos h0) h1
  rw [Real.log_mul (by positivity) u0.ne', Real.log_exp] at h2
  nlinarith [h u hu (v.pos_iff.1 u0)]

lemma int' {z : ℤ} (hκ : 0 ≤ κ) (h : |(z : ℝ)| ≤ exp c) :
    HasLogSizeLe v κ (κ * c) (z : K) := by
  have := sum' (v := v) (r := 0) (c := c) (s := .range z.natAbs) (f := fun _ => 1)
    (by simp [HasLogSizeLe]) hκ (by simpa)
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = n at this <;>
    simpa [HasLogSizeLe] using this

end HasLogSizeLe

/-- Heterogeneous finite product-formula certificate: local expansion counts
can depend on the place, and the dictionary predicate can be any monotone
cost family. The proof is the original GLN product-formula cancellation,
with the exact finite place-wise logarithmic budgets retained. -/
theorem HasBoundedExpansion.product_formula
    {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {κ H c X : ℝ} {d x : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasBoundedExpansion (V p) κ H (d p) (fun y => N (x p + y)) T)
    (hκ : 0 ≤ κ) (hc : card (α × β) ≤ exp c)
    (hX : ∑ p, (x p - X + κ * (H + c + d p)) < 0) (e : ℝ)
    (hT : ∀ i j, (T i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F (T.map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (d p) * exp (d p) ∧ ∀ f ∈ F, N (X + e) f := by
  classical
  choose I _ E S hI hS r F h1 h2 h3 h4 using h
  refine ⟨(Finset.univ.biUnion fun p => Finset.univ.biUnion (F p)).filter (N (X + e)),
    fun ℓ hℓ hF => ?_, ?_, fun f hf => (Finset.mem_filter.1 hf).2⟩
  swap
  · refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))).trans ?_
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    calc
      _ ≤ ∑ _ : I p, exp (d p) := Finset.sum_le_sum fun i _ => h3 p i
      _ = card (I p) * exp (d p) := by simp
      _ ≤ _ := by gcongr; exact hI p
  by_contra h0
  have small (p) : HasLogSizeLe (V p) κ (x p - X + κ * (H + c + d p)) (matrixPair ℓ (T.map (·.coeff e))) := by
    have : matrixPair ℓ (T.map (·.coeff e)) = ∑ i, if E p i = e then matrixPair ℓ (S p i) else 0 := by
      simp only [matrixPair, Matrix.map_apply, hS p, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        Finset.mul_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [Finset.sum_comm (t := (.univ : Finset (I p)))]
      simp
    rw [this]
    refine (HasLogSizeLe.sum' (r := κ * H + (x p - X) + κ * c) (fun i _ => ?_) hκ (hI p)).mono' (by linarith)
    split_ifs with he
    swap; · exact HasLogSizeLe.zero'
    by_cases hr : r p i ≤ x p - X
    · rw [matrixPair, ← Fintype.sum_prod_type']
      exact .sum' (fun _ _ => (HasLogSizeLe.int' hκ (hℓ _ _)).mul ((h1 _ _ _ _).mono' hr)) hκ hc
    · rw [h2 p i ℓ hℓ fun f hf => hF f (Finset.mem_filter.2
        ⟨by simpa using ⟨p, i, hf⟩, hN (by linarith) (h4 p i f hf)⟩)]
      exact HasLogSizeLe.zero'
  have hprod := Real.log_nonneg (hO (matrixPair ℓ (T.map (·.coeff e))) (sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (intCast_mem _ _) (hT _ _)) h0)
  rw [Real.log_prod fun p _ => (V p).ne_zero h0] at hprod
  have h5 := Finset.sum_le_sum (s := .univ) fun p _ => small p h0
  rw [← Finset.mul_sum] at h5
  linarith [mul_nonneg hκ hprod]

#print axioms Nightfall.GLN.HasBoundedExpansion.product_formula
end Nightfall.GLN
