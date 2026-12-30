module
public import AsymmetricParameters
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace Nightfall.GLN

theorem dirichlet_parameter7 (m d : ℝ) (hm : 3 ≤ m) (hd : 0 ≤ d) (hdm : d ≤ m) :
 let k := ⌈(6/5:ℝ)*m^2⌉₊
 let N := ⌈2*(m^4+1)⌉₊
 (k:ℝ)*((N:ℝ)-1) ≤ m^7 ∧ d*Real.log ((k:ℝ)*((N:ℝ)-1)+1) < (k:ℝ)*Real.log 9 := by
 dsimp
 let k : ℝ := (⌈(6/5:ℝ)*m^2⌉₊ : ℕ)
 let N : ℝ := (⌈2*(m^4+1)⌉₊ : ℕ)
 change k*(N-1) ≤ m^7 ∧ d*Real.log (k*(N-1)+1) < k*Real.log 9
 have hm2 : 9 ≤ m^2 := by nlinarith [sq_nonneg (m-3)]
 have hm4 : 81 ≤ m^4 := by
   calc
     (81:ℝ)=3^4 := by norm_num
     _ ≤ m^4 := by gcongr
 have hm6 : 729 ≤ m^6 := by
   calc
     (729:ℝ)=3^6 := by norm_num
     _ ≤ m^6 := by gcongr
 have hklo : (6/5:ℝ)*m^2 ≤ k := Nat.le_ceil _
 have hkhi : k < (6/5:ℝ)*m^2+1 := Nat.ceil_lt_add_one (by positivity)
 have hNlo : 2*(m^4+1) ≤ N := Nat.le_ceil _
 have hNhi : N < 2*(m^4+1)+1 := Nat.ceil_lt_add_one (by positivity)
 have hk : k ≤ (59/45:ℝ)*m^2 := by linarith
 have hn : N-1 ≤ (164/81:ℝ)*m^4 := by linarith
 have hk0 : 0 ≤ k := by positivity
 have hN0 : 0 ≤ N-1 := by linarith
 have hb : k*(N-1) ≤ (8/3:ℝ)*m^6 := by
   calc
     _ ≤ ((59/45:ℝ)*m^2)*((164/81:ℝ)*m^4) := by gcongr
     _ = (9676/3645:ℝ)*m^6 := by ring
     _ ≤ (8/3:ℝ)*m^6 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
 have hm7 : 3*m^6 ≤ m^7 := by
   calc
     3*m^6 ≤ m*m^6 := mul_le_mul_of_nonneg_right hm (by positivity)
     _ = m^7 := by ring
 have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
 have hlog9 : Real.log 9 = 2*Real.log 3 := by rw [show (9:ℝ)=3^2 by norm_num,Real.log_pow]; norm_num
 have htan : Real.log m ≤ Real.log 3+(m-3)/3 := by
   have h := Real.log_le_sub_one_of_pos (x := m/3) (by positivity)
   rw [Real.log_div (by positivity : m ≠ 0) (by norm_num)] at h
   linarith
 have hlin : Real.log 3+6*Real.log m < (12/5:ℝ)*m*Real.log 3 := by
   have hh := mul_nonneg (show 0 ≤ m-3 by linarith) (show 0 ≤ (12/5:ℝ)*Real.log 3-2 by linarith)
   nlinarith
 have hprod : k*(N-1)+1 ≤ 3*m^6 := by linarith
 have hpos : 0 < k*(N-1)+1 := by linarith [mul_nonneg hk0 hN0]
 have hl0 : 0 ≤ Real.log (k*(N-1)+1) := Real.log_nonneg (by linarith [mul_nonneg hk0 hN0])
 refine ⟨by linarith,?_⟩
 calc
   d*Real.log (k*(N-1)+1) ≤ m*Real.log (k*(N-1)+1) := by gcongr
   _ ≤ m*Real.log (3*m^6) := by gcongr
   _ = m*(Real.log 3+6*Real.log m) := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
   _ < m*((12/5:ℝ)*m*Real.log 3) := mul_lt_mul_of_pos_left hlin (by positivity)
   _ = ((6/5:ℝ)*m^2)*Real.log 9 := by rw [hlog9]; ring
   _ ≤ k*Real.log 9 := by gcongr <;> rw [hlog9] <;> linarith

#print axioms Nightfall.GLN.dirichlet_parameter7
end Nightfall.GLN
