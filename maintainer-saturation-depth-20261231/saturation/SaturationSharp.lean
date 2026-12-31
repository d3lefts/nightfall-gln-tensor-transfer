import DeterminantalProduct
import OptimalDepth

open scoped BigOperators
open Finset
namespace Nightfall.GLN.Optimal
open Robust

def fixedChain (c p : ℕ) (r : Fin p) (j : Fin (p+1)) : ℤ :=
  (if j=r.castSucc then 1 else 0) - (c:ℤ)*(if j=r.succ then 1 else 0)

noncomputable def fixedDict (c p : ℕ) : Finset (Fin (p+1) → ℤ) :=
  univ.image (fixedChain c p)

def fixedTarget (p : ℕ) (i : Fin (p+1)) : ℚ := if i=Fin.last p then 1 else 0

theorem fixedChain_eval (c p : ℕ) (r : Fin p) (l : Fin (p+1) → ℤ) :
    intEval l (fixedChain c p r) = l r.castSucc - (c:ℤ)*l r.succ := by
  classical
  unfold intEval fixedChain
  simp only [mul_sub,Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (p+1), l j * (if j=r.castSucc then 1 else 0 : ℤ)) = l r.castSucc := by simp [mul_ite]
  have h2 : (∑ j : Fin (p+1), l j*((c:ℤ)*(if j=r.succ then 1 else 0))) = (c:ℤ)*l r.succ := by
    calc
      _ = ∑ j : Fin (p+1), (c:ℤ)*(l j*(if j=r.succ then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [← Finset.mul_sum]; simp [mul_ite]
  rw [h1,h2]

theorem fixedChain_bounded (c p : ℕ) (hc : 1 ≤ c) :
    ∀ g ∈ fixedDict c p, Bounded (c:ℝ) g := by
  intro g hg
  obtain ⟨r,_,rfl⟩ := mem_image.mp hg
  intro j
  have hcR : (1:ℝ) ≤ c := by exact_mod_cast hc
  unfold fixedChain
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

theorem fixedChain_annihilator (c p : ℕ) (l : Fin (p+1) → ℤ)
    (h : ∀ g ∈ fixedDict c p, intEval l g = 0) :
    l 0 = (c:ℤ)^p*l (Fin.last p) := by
  have hstep (r : ℕ) (hr : r<p) : l ⟨r,by omega⟩ = (c:ℤ)*l ⟨r+1,by omega⟩ := by
    let i : Fin p := ⟨r,hr⟩
    have hh := h (fixedChain c p i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    rw [fixedChain_eval] at hh
    exact sub_eq_zero.mp hh
  have hrec (r : ℕ) (hr : r≤p) : l 0 = (c:ℤ)^r*l ⟨r,by omega⟩ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ih (by omega),hstep r (by omega),pow_succ]
      ring
  exact hrec p le_rfl

/-- In fixed dimension p+1, no exponent smaller than p can guarantee exact
recovery by finite-height tests, even for a bounded sparse chain dictionary. -/
theorem fixed_saturation_lower (c p : ℕ) (hc : 1 ≤ c) (H : ℝ) (hH : H < (c:ℝ)^p) :
    RobustHull H 1 (fixedDict c p) (fixedTarget p) ∧
      ∃ a : Fin (p+1) → ℚ, a ⬝ᵥ fixedTarget p ≠ 0 ∧
        ∀ g ∈ fixedDict c p, (a ⬝ᵥ (fun j => (g j : ℚ))) = 0 := by
  classical
  constructor
  · apply (robust_one_iff _ _ _).mpr
    intro l hl hAnn
    have ha : ∀ g ∈ fixedDict c p, intEval l g = 0 := by
      intro g hg
      exact hAnn g hg
    have hr := fixedChain_annihilator c p l ha
    by_contra hn
    have hpair : pair l (fixedTarget p) = (l (Fin.last p):ℚ) := by simp [pair,fixedTarget,mul_ite]
    change pair l (fixedTarget p) ≠ 0 at hn
    rw [hpair] at hn
    have hn' : l (Fin.last p) ≠ 0 := by exact_mod_cast hn
    have habs : 1 ≤ |(l (Fin.last p) : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
    have hr' : (l 0:ℝ) = (c:ℝ)^p*(l (Fin.last p):ℝ) := by exact_mod_cast hr
    have hb := hl 0
    rw [hr',abs_mul,abs_of_nonneg (by positivity)] at hb
    have hh : (c:ℝ)^p ≤ (c:ℝ)^p*|(l (Fin.last p):ℝ)| := by simpa using mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ (c:ℝ)^p)
    exact (not_le_of_gt hH) (hh.trans hb)
  · let a : Fin (p+1) → ℤ := fun j => (c:ℤ)^(p-j.val)
    refine ⟨fun j => (a j : ℚ),?_,?_⟩
    · simp [dotProduct,fixedTarget,mul_ite,a]
    · intro g hg
      obtain ⟨r,_,rfl⟩ := mem_image.mp hg
      have hzero : intEval a (fixedChain c p r) = 0 := by
        rw [fixedChain_eval]
        have hp : p - r.val = (p-(r.val+1))+1 := by omega
        simp only [a,Fin.val_castSucc,Fin.val_succ]
        rw [hp,pow_succ]
        ring
      have hc0 : (intEval a (fixedChain c p r) : ℚ) = 0 := by exact_mod_cast hzero
      simpa [intEval,dotProduct] using hc0

#print axioms Nightfall.GLN.Optimal.fixedChain_eval
#print axioms Nightfall.GLN.Optimal.fixedChain_bounded
#print axioms Nightfall.GLN.Optimal.fixedChain_annihilator
#print axioms Nightfall.GLN.Optimal.fixed_saturation_lower

end Nightfall.GLN.Optimal
