module
public import CoefficientSupport
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Finset
open scoped BigOperators
namespace IsUltra
variable {K J : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma sum_le_bound (hu : IsUltra v) {s : Finset J} {f : J → K} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) :
    v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using hM
  | cons i s hi ih =>
    rw [sum_cons]
    exact (hu _ _).trans (max_le (h i (mem_cons_self ..)) (ih fun i hi' => h i (mem_cons_of_mem hi')))

lemma int_le_one (hu : IsUltra v) (z : ℤ) : v (z:K) ≤ 1 := by
  by_cases h0 : (z:K)=0
  · simp [h0]
  have hh := HasLogSizeLe.int_ultra hu (κ:=1) (by norm_num) z h0
  have hlog : Real.log (v (z:K)) ≤ 0 := by simpa using hh
  simpa using (Real.log_le_iff_le_exp (v.pos h0)).mp hlog
end IsUltra

lemma absValue_int_le_abs {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z:K) ≤ |(z:ℝ)| := by
  have hn (n : ℕ) : v (n:K) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ]
      exact (v.add_le _ _).trans (by simpa using add_le_add_right ih (1:ℝ))
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = n <;>
    simpa using hn n

variable {K α β : Type} [Field K] [Fintype α] [Fintype β]

lemma matrixPair_mass (v : AbsoluteValue K ℝ) {B : ℝ} {ℓ : Matrix α β ℤ}
    (hℓ : BddMatrix B ℓ) (S : Matrix α β K) :
    v (matrixPair ℓ S) ≤ B * (∑ a, ∑ b, v (S a b)) := by
  classical
  unfold matrixPair
  calc
    _ ≤ ∑ a, v (∑ b, (ℓ a b:K)*S a b) := v.sum_le _ _
    _ ≤ ∑ a, ∑ b, v ((ℓ a b:K)*S a b) := Finset.sum_le_sum fun a _ => v.sum_le _ _
    _ ≤ ∑ a, ∑ b, B*v (S a b) := by
      apply Finset.sum_le_sum; intro a _
      apply Finset.sum_le_sum; intro b _
      rw [map_mul]
      exact mul_le_mul_of_nonneg_right ((absValue_int_le_abs v (ℓ a b)).trans (hℓ a b)) (v.nonneg _)
    _ = _ := by simp [Finset.mul_sum]

lemma matrixPair_ultra_mass (v : AbsoluteValue K ℝ) (hu : IsUltra v)
    (ℓ : Matrix α β ℤ) (S : Matrix α β K) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ a b, v (S a b) ≤ M) : v (matrixPair ℓ S) ≤ M := by
  classical
  unfold matrixPair
  refine hu.sum_le_bound hM fun a _ => hu.sum_le_bound hM fun b _ => ?_
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right (hu.int_le_one (ℓ a b)) (v.nonneg _)).trans (by simpa using hs a b)

lemma matrixPair_sum (ℓ : Matrix α β ℤ) {J : Type} (s : Finset J) (S : J → Matrix α β K) :
    matrixPair ℓ (∑ j ∈ s, S j) = ∑ j ∈ s, matrixPair ℓ (S j) := by
  classical
  simp only [matrixPair,Matrix.sum_apply,Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Finite selection/certification law. At every place choose arbitrary summands
to annihilate by their original dictionaries. The remainder is tested by the
actual local residual mass, not global worst-case height/count/log budgets.
There is no polynomial, common expansion count, or dictionary-size hypothesis. -/
theorem residual_mass_certificate
    {P : Type} [Fintype P] [DecidableEq P]
    {I : P → Type} [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {M : Matrix α β K} {B X : ℝ} {N : ℝ → Matrix α β ℤ → Prop}
    (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (S : ∀ p, I p → Matrix α β K) (F : ∀ p, I p → Finset (Matrix α β ℤ))
    (selected : ∀ p, Finset (I p)) (mass : P → ℝ)
    (hM : ∀ p, M = ∑ i, S p i) (hOM : ∀ a b, M a b ∈ O)
    (hO : ∀ z ∈ O, z ≠ 0 → 1 ≤ ∏ p, V p z)
    (hNear : ∀ p i, i ∈ selected p → NearMatrix B (F p i) (S p i))
    (hCost : ∀ p i, i ∈ selected p → ∀ f ∈ F p i, N X f)
    (hmass : ∀ p, 0 ≤ mass p)
    (hArch : ∀ p ∈ arch, B * (∑ i ∈ univ \ selected p, ∑ a, ∑ b, V p (S p i a b)) ≤ mass p)
    (hUltra : ∀ p ∉ arch, ∀ i ∉ selected p, ∀ a b, V p (S p i a b) ≤ mass p)
    (hStrict : ∏ p, mass p < 1) :
    ∃ D : Finset (Matrix α β ℤ), NearMatrix B D M ∧
      D.card ≤ ∑ p, ∑ i ∈ selected p, (F p i).card ∧ ∀ f ∈ D, N X f := by
  classical
  let D := univ.biUnion fun p => (selected p).biUnion (F p)
  have hsub (p : P) (i : I p) (hi : i ∈ selected p) (f : Matrix α β ℤ) (hf : f ∈ F p i) :
      f ∈ D := by
    dsimp [D]
    exact mem_biUnion.mpr ⟨p,mem_univ _,mem_biUnion.mpr ⟨i,hi,hf⟩⟩
  refine ⟨D,?_,?_,?_⟩
  · intro ℓ hℓ hAnn
    by_contra h0
    have hkill (p : P) (i : I p) (hi : i ∈ selected p) : matrixPair ℓ (S p i) = 0 :=
      hNear p i hi ℓ hℓ fun f hf => hAnn f (hsub p i hi f hf)
    have hrem (p : P) : matrixPair ℓ M = ∑ i ∈ univ \ selected p, matrixPair ℓ (S p i) := by
      rw [hM p,matrixPair_sum]
      have hcompl := sum_sdiff (f:=fun i => matrixPair ℓ (S p i)) (subset_univ (selected p))
      rw [sum_eq_zero (fun i hi => hkill p i hi),add_zero] at hcompl
      exact hcompl.symm
    have hp (p : P) : V p (matrixPair ℓ M) ≤ mass p := by
      rw [hrem p]
      by_cases ha : p ∈ arch
      · calc
          _ ≤ ∑ i ∈ univ \ selected p, V p (matrixPair ℓ (S p i)) := (V p).sum_le _ _
          _ ≤ ∑ i ∈ univ \ selected p, B*(∑ a,∑ b,V p (S p i a b)) :=
            Finset.sum_le_sum fun i _ => matrixPair_mass (V p) hℓ _
          _ = B*(∑ i ∈ univ \ selected p, ∑ a,∑ b,V p (S p i a b)) := by rw [Finset.mul_sum]
          _ ≤ mass p := hArch p ha
      · refine (hu p ha).sum_le_bound (hmass p) fun i hi => ?_
        exact matrixPair_ultra_mass (V p) (hu p ha) ℓ _ (hmass p)
          (hUltra p ha i (mem_sdiff.mp hi).2)
    have hprod := hO (matrixPair ℓ M)
      (sum_mem fun a _ => sum_mem fun b _ => mul_mem (intCast_mem _ _) (hOM a b)) h0
    exact (not_lt_of_ge hprod) ((Finset.prod_le_prod₀ (fun p _ => (V p).nonneg _) (fun p _ => hp p)).trans_lt hStrict)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  · intro f hf
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hf
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hp
    exact hCost p i hi f hfi

#print axioms residual_mass_certificate
end Nightfall.GLN
