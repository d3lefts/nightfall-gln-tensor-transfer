module
public import SharpBohr
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Fourier
open Finset Real Polynomial
open scoped BigOperators

def dirichletPoly (N k : ℕ) : Polynomial ℕ := (∑ j ∈ range N, X ^ j)^k

lemma dirichlet_degree (N k : ℕ) : (dirichletPoly N k).natDegree ≤ k*(N-1) := by
  unfold dirichletPoly
  apply natDegree_pow_le_of_le
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_X_pow_le j).trans (by have := mem_range.mp hj; omega)

lemma dirichlet_eval (N k : ℕ) (z : ℂ) :
    (∑ j ∈ range (k*(N-1)+1), ((dirichletPoly N k).coeff j : ℂ) * z^j) =
      (∑ j ∈ range N, z^j)^k := by
  have he := eval₂_eq_sum_range' (Nat.castRingHom ℂ) (Nat.lt_succ_of_le (dirichlet_degree N k)) z
  change (dirichletPoly N k).eval₂ (Nat.castRingHom ℂ) z = (∑ j ∈ range (k*(N-1)+1), ((dirichletPoly N k).coeff j : ℂ) * z^j) at he
  rw [← he]
  change (eval₂RingHom (Nat.castRingHom ℂ) z) ((∑ j ∈ range N, X ^ j)^k) = _
  rw [map_pow,map_sum]
  simp

lemma dirichlet_sum (N k : ℕ) :
    (∑ j ∈ range (k*(N-1)+1), (dirichletPoly N k).coeff j) = N^k := by
  have h := dirichlet_eval N k 1
  simp only [one_pow,mul_one,sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum,← Nat.cast_pow] at h
  exact_mod_cast h

lemma dirichlet_central (N k : ℕ) :
    (N^(2*k) : ℝ) ≤ (k*(N-1)+1 : ℕ) * (∑ j ∈ range (k*(N-1)+1), ((dirichletPoly N k).coeff j : ℝ)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (k*(N-1)+1)) (f := fun j => ((dirichletPoly N k).coeff j : ℝ))
  rw [← Nat.cast_sum,dirichlet_sum,card_range,Nat.cast_pow,← pow_mul] at h
  simpa [mul_comm k 2] using h

lemma norm_wave_sub_one (x : ℝ) :
    ‖expTwoPiI₂ x - 1‖ = 2 * |sin (π*x)| := by
  rw [expTwoPiI₂, mul_comm ((2 * π * x : ℝ) : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x / 2 : ℝ) = π*x by ring]
  simp [Real.norm_eq_abs,abs_mul]

lemma sin_pi_small_lower (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1/6) : 3*η ≤ sin (π*η) := by
  have h := (strictConcaveOn_sin_Icc).concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show π/6 ∈ Set.Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
    (show 0 ≤ 1-6*η by linarith)
    (show 0 ≤ 6*η by positivity)
    (show 1-6*η+6*η = 1 by ring)
  simp only [smul_eq_mul, mul_zero,zero_add,sin_zero,sin_pi_div_six] at h
  rw [show 6*η*(π/6)=π*η by ring] at h
  linarith

lemma norm_dirichlet_le (N : ℕ) (x : ℝ) :
    ‖∑ j ∈ range N, (expTwoPiI₂ x)^j‖ ≤ N := by
  calc
    _ ≤ ∑ j ∈ range N, ‖(expTwoPiI₂ x)^j‖ := norm_sum_le _ _
    _ = _ := by simp

lemma norm_dirichlet_far (N : ℕ) (η x : ℝ) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hN : 1 ≤ (N:ℝ)*η) (hx : η ≤ |x - round x|) :
    ‖∑ j ∈ range N, (expTwoPiI₂ x)^j‖ ≤ (N:ℝ)/3 := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1/2 := abs_sub_round x
  have hw : expTwoPiI₂ x = expTwoPiI₂ y := by
    rw [show x = y + (round x : ℝ) by dsimp [y]; ring,expTwoPiI_add₁₁,exponential_int,mul_one]
  have hs : 3*η ≤ sin (π*|y|) := (sin_pi_small_lower η hη.le hη').trans
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_nonneg pi_pos.le hη.le,pi_pos]) (by nlinarith [mul_le_mul_of_nonneg_left hy pi_pos.le]) (by gcongr))
  have hySin : 0 ≤ sin (π*|y|) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hy pi_pos.le,pi_pos])
  have habs : |sin (π*y)| = sin (π*|y|) := by
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hySin ⊢
      exact abs_of_nonneg hySin
    · rw [abs_of_neg hy0, mul_neg, sin_neg] at hySin ⊢
      exact abs_of_nonpos (by linarith)
  have hden : 6*η ≤ ‖expTwoPiI₂ x-1‖ := by rw [hw,norm_wave_sub_one,habs]; linarith
  have hgeom := congrArg norm (geom_sum_mul (expTwoPiI₂ x) N)
  rw [norm_mul] at hgeom
  have hnum : ‖(expTwoPiI₂ x)^N-1‖ ≤ 2 := by
    calc
      _ ≤ ‖(expTwoPiI₂ x)^N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  have hupper : ‖∑ j ∈ range N, (expTwoPiI₂ x)^j‖ * (6*η) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hgeom.le.trans hnum)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).2
  nlinarith [mul_le_mul_of_nonneg_right hN (show 0 ≤ ‖∑ j ∈ range N, (expTwoPiI₂ x)^j‖ by positivity)]

#print axioms dirichlet_central
#print axioms norm_dirichlet_far
end Nightfall.GLN.Fourier
