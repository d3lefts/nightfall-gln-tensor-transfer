module
public import Arithmetic7
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Finset
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker
open scoped BigOperators

/-- The strong triangle inequality at a local absolute value. -/
def IsUltra {K : Type} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x y, v (x+y) ≤ max (v x) (v y)

namespace HasLogSizeLe
variable {K J : Type} [Field K] {v : AbsoluteValue K ℝ} {κ r : ℝ}
theorem add_ultra {x y : K} (hu : IsUltra v) (hκ : 0 ≤ κ)
    (hx : HasLogSizeLe v κ r x) (hy : HasLogSizeLe v κ r y) :
    HasLogSizeLe v κ r (x+y) := by
  intro h0
  have hh := hu x y
  rcases le_total (v x) (v y) with h | h
  · rw [max_eq_right h] at hh
    have hypos := (v.pos h0).trans_le hh
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (v.pos h0) hh) hκ).trans (hy (v.pos_iff.1 hypos))
  · rw [max_eq_left h] at hh
    have hxpos := (v.pos h0).trans_le hh
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (v.pos h0) hh) hκ).trans (hx (v.pos_iff.1 hxpos))

theorem sum_ultra {s : Finset J} {f : J → K} (hu : IsUltra v) (hκ : 0 ≤ κ)
    (h : ∀ j ∈ s, HasLogSizeLe v κ r (f j)) :
    HasLogSizeLe v κ r (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using (zero' (v:=v) (κ:=κ) (r:=r))
  | cons j s hj ih =>
    rw [sum_cons]
    exact add_ultra hu hκ (h j (mem_cons_self ..)) (ih fun j hj' => h j (mem_cons_of_mem hj'))

theorem int_ultra (hu : IsUltra v) (hκ : 0 ≤ κ) (z : ℤ) :
    HasLogSizeLe v κ 0 (z:K) := by
  have hn (n : ℕ) : HasLogSizeLe v κ 0 (n:K) := by
    induction n with
    | zero => simpa using (zero' (v:=v) (κ:=κ) (r:=0))
    | succ n ih =>
      rw [Nat.cast_succ]
      exact add_ultra hu hκ ih (by simp [HasLogSizeLe])
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = n
  · simpa using hn n
  · simpa [HasLogSizeLe] using hn n

end HasLogSizeLe

/-- A coefficient-specific collection of local summands. No other polynomial
coefficient can affect the arithmetic overhead or retained dictionary. -/
def HasCoefficientSlice {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s e : ℝ)
    (N : ℝ → Matrix α β ℤ → Prop) (M : Matrix α β K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Matrix α β K), card I ≤ exp t ∧
    (∀ a b, M a b = ∑ i, S i a b) ∧ ∀ i, ∃ r F,
      (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
      F.card ≤ exp s ∧ ∀ f ∈ F, N (e-r) f

/-- Local arithmetic recovery with a place-specific strong triangle inequality.
At ultrametric places, integer multiplication and both sums are lossless. -/
theorem HasCoefficientSlice.product_formula_mixed
    {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P] [DecidableEq P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {M : Matrix α β K} {κ H c X e : ℝ} {t s x : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop}
    (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasCoefficientSlice (V p) κ H (t p) (s p) e (fun y => N (x p + y)) M)
    (hκ : 0 ≤ κ) (hc : card (α × β) ≤ exp c)
    (hX : ∑ p, (x p - X + if p ∈ arch then κ*(H+c+t p) else 0) < 0)
    (hM : ∀ i j, M i j ∈ O) :
    ∃ F, NearMatrix (exp H) F M ∧
      (F.card : ℝ) ≤ ∑ p, exp (t p) * exp (s p) ∧ ∀ f ∈ F, N (X + e) f := by
  classical
  choose I _ S hI hS r F h1 h2 h3 h4 using h
  refine ⟨(Finset.univ.biUnion fun p => Finset.univ.biUnion (F p)).filter (N (X + e)),
    fun ℓ hℓ hF => ?_, ?_, fun f hf => (Finset.mem_filter.1 hf).2⟩
  swap
  · refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))).trans ?_
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    calc
      _ ≤ ∑ _ : I p, exp (s p) := Finset.sum_le_sum fun i _ => h3 p i
      _ = card (I p) * exp (s p) := by simp
      _ ≤ _ := by gcongr; exact hI p
  by_contra h0
  have small (p) : HasLogSizeLe (V p) κ (x p - X + if p ∈ arch then κ*(H+c+t p) else 0) (matrixPair ℓ M) := by
    have heq : matrixPair ℓ M = ∑ i, matrixPair ℓ (S p i) := by
      simp only [matrixPair,hS p,Finset.mul_sum]
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [heq]
    have kill (i : I p) (hr : x p-X < r p i) : matrixPair ℓ (S p i) = 0 := by
      exact h2 p i ℓ hℓ fun f hf => hF f (Finset.mem_filter.2
        ⟨by simpa using ⟨p, i, hf⟩, hN (by linarith) (h4 p i f hf)⟩)
    by_cases hp : p ∈ arch
    · rw [if_pos hp]
      refine (HasLogSizeLe.sum' (r := κ * H + (x p - X) + κ * c) (fun i _ => ?_) hκ (hI p)).mono' (by linarith)
      by_cases hr : r p i ≤ x p - X
      · rw [matrixPair, ← Fintype.sum_prod_type']
        exact .sum' (fun _ _ => (HasLogSizeLe.int' hκ (hℓ _ _)).mul ((h1 _ _ _ _).mono' hr)) hκ hc
      · rw [kill i (lt_of_not_ge hr)]
        exact HasLogSizeLe.zero'
    · rw [if_neg hp,add_zero]
      refine HasLogSizeLe.sum_ultra (hu p hp) hκ fun i _ => ?_
      by_cases hr : r p i ≤ x p-X
      · rw [matrixPair,← Fintype.sum_prod_type']
        refine HasLogSizeLe.sum_ultra (hu p hp) hκ fun a _ => ?_
        simpa only [zero_add] using (HasLogSizeLe.int_ultra (hu p hp) hκ (ℓ a.1 a.2)).mul ((h1 p i a.1 a.2).mono' hr)
      · rw [kill i (lt_of_not_ge hr)]
        exact HasLogSizeLe.zero'
  have hprod := Real.log_nonneg (hO (matrixPair ℓ M) (sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (intCast_mem _ _) (hM _ _)) h0)
  rw [Real.log_prod fun p _ => (V p).ne_zero h0] at hprod
  have h5 := Finset.sum_le_sum (s := .univ) fun p _ => small p h0
  rw [← Finset.mul_sum] at h5
  linarith [mul_nonneg hκ hprod]

#print axioms HasLogSizeLe.sum_ultra
#print axioms HasCoefficientSlice.product_formula_mixed
end Nightfall.GLN
