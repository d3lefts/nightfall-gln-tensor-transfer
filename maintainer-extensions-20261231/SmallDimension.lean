module
public import FullTransfer
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Fourier
open Finset
open scoped BigOperators
variable {κ K : Type*} [Fintype κ] [Field K] [CharZero K]
theorem hull_small_dimension (G : Finset (κ → ℤ)) (U v : κ → K) (m : ℝ)
    (hm : 2 ≤ m) (hd : Fintype.card κ ≤ 2)
    (hG : ∀ g ∈ G, ∀ i, |(g i : ℝ)| ≤ m)
    (hU : Hull (m^7) G U)
    (hv : ∀ g ∈ G, ∑ j, v j * (g j : K) = 0) :
    ∑ j, v j * U j = 0 := by
  classical
  have hm7 : m ≤ m^7 := by
    calc
      m = m*1 := by ring
      _ ≤ m*m^6 := by gcongr; exact one_le_pow₀ (by linarith)
      _ = m^7 := by ring
  by_cases hz : ∀ g ∈ G, ∀ j, g j = 0
  · have hzero (i : κ) : U i = 0 := by
      let a : κ → ℤ := fun j => if j=i then 1 else 0
      have ha : ∀ j, |(a j:ℝ)| ≤ m^7 := by
        intro j
        dsimp [a]
        split_ifs <;> norm_num <;> linarith
      have hh : ∀ g ∈ G, ∑ j, a j*g j = 0 := by
        intro g hg
        simp [hz g hg]
      have H := hU a ha hh
      simpa [a] using H
    simp [hzero]
  push_neg at hz
  obtain ⟨g,hg,i,hi⟩ := hz
  have hiK : (g i : K) ≠ 0 := by exact_mod_cast hi
  by_cases hs : ∀ j : κ, j=i
  · have hu : (univ : Finset κ) = {i} := by
      ext j
      simp [hs j]
    have hgi := hv g hg
    rw [hu,sum_singleton] at hgi ⊢
    rw [(mul_eq_zero.mp hgi).resolve_right hiK,zero_mul]
  push_neg at hs
  obtain ⟨j,hji⟩ := hs
  have hu : (univ : Finset κ) = {i,j} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_pair hji.symm,card_univ]
    exact hd
  have hgpair := hv g hg
  rw [hu,sum_pair] at hgpair ⊢
  swap; · exact hji.symm
  swap; · exact hji.symm
  by_cases hdet : ∃ f ∈ G, g i * f j ≠ g j * f i
  · obtain ⟨f,hf,hdet⟩ := hdet
    have hfpair := hv f hf
    rw [hu,sum_pair hji.symm] at hfpair
    have hdK : ((g i : K)*(f j : K)-(g j : K)*(f i : K)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hdet
    have hvi : v i = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hdK
      linear_combination (f j : K)*hgpair - (g j : K)*hfpair
    have hvj : v j = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hdK
      linear_combination (g i : K)*hfpair - (f i : K)*hgpair
    simp [hvi,hvj]
  push_neg at hdet
  let a : κ → ℤ := fun l => if l=i then g j else -g i
  have ha : ∀ l, |(a l:ℝ)| ≤ m^7 := by
    intro l
    dsimp [a]
    split_ifs
    · exact (hG g hg j).trans hm7
    · push_cast
      rw [abs_neg]
      exact (hG g hg i).trans hm7
  have hAnn : ∀ f ∈ G, ∑ l, a l*f l = 0 := by
    intro f hf
    rw [hu,sum_pair hji.symm]
    simp [a,hji]
    linarith [hdet f hf]
  have hpair := hU a ha hAnn
  rw [hu,sum_pair hji.symm] at hpair
  simp [a,hji] at hpair
  apply (mul_eq_zero.mp ?_).resolve_left hiK
  linear_combination U i*hgpair - v j*hpair

#print axioms hull_small_dimension
end Nightfall.GLN.Fourier
