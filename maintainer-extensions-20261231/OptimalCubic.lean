import MultiProductFormula
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Optimal

open Robust

def chain (c : ℕ) (i : Fin 3) (j : Fin 4) : ℤ :=
  if j.val = i.val then 1 else if j.val = i.val+1 then -(c:ℤ) else 0

noncomputable def dict (c : ℕ) : Finset (Fin 4 → ℤ) := univ.image (chain c)

def target (j : Fin 4) : ℚ := if j = 3 then 1 else 0

def second (c : ℕ) (j : Fin (c+1)) : ℤ := if j = Fin.last c then 1 else (c:ℤ)

def witness (c : ℕ) (i : Fin 4) (j : Fin (c+1)) : ℤ :=
  if i = 0 then (if j = Fin.last c then 0 else (c:ℤ))
  else if i = 1 then (if j.val = 0 then (c:ℤ) else 0)
  else if i = 2 then (if j.val = 0 then 1 else 0)
  else (if j = Fin.last c then 1 else 0)

theorem chain_bound (c : ℕ) (hc : 1 ≤ c) : ∀ f ∈ dict c, Bounded (c+1:ℝ) f := by
  classical
  intro f hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  intro j
  unfold chain
  split_ifs <;> simp <;> positivity

theorem second_bound (c : ℕ) : Bounded (c+1:ℝ) (second c) := by
  intro j
  unfold second
  split_ifs <;> simp <;> positivity

theorem witness_bound (c : ℕ) : ∀ i j, |(witness c i j : ℝ)| ≤ (c:ℝ)+1 := by
  intro i j
  unfold witness
  split_ifs <;> simp <;> positivity

theorem chain_annihilator (c : ℕ) (l : Fin 4 → ℤ)
    (ha : ∀ f ∈ dict c, ∑ i,l i*f i=0) : l 0 = (c:ℤ)^3*l 3 := by
  have h (i : Fin 3) := ha (chain c i) (mem_image_of_mem _ (mem_univ i))
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [chain,Fin.sum_univ_succ] at h0 h1 h2
  nlinarith only [h0,h1,h2,congrArg (fun x : ℤ => (c:ℤ)*x) h1,congrArg (fun x : ℤ => (c:ℤ)^2*x) h2]

theorem near_below_cube (c : ℕ) (hc : 1 ≤ c) (H : ℝ) (hH : H < (c:ℝ)^3) :
    Fourier.Hull H (dict c) target := by
  classical
  intro l hl ha
  have hrec := chain_annihilator c l ha
  have h3 : l 3 = 0 := by
    by_contra hn
    have habs : 1 ≤ |(l 3 : ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |l 3| from Int.one_le_abs hn)
    have hc0 : 0 ≤ (c:ℝ)^3 := by positivity
    have hrecR : (l 0 : ℝ) = (c:ℝ)^3*(l 3 : ℝ) := by exact_mod_cast hrec
    have hbound := hl 0
    rw [hrecR,abs_mul,abs_of_nonneg hc0] at hbound
    nlinarith [mul_le_mul_of_nonneg_left habs hc0]
  simp [target,Fin.sum_univ_succ,h3]

theorem contract_witness (c : ℕ) (hc : 3 ≤ c) (i : Fin 4) :
    contract (witness c) (second c) i =
      (if i = 0 then (c:ℤ)^3 else if i = 1 then (c:ℤ)^2 else if i = 2 then (c:ℤ) else 1) := by
  classical
  fin_cases i
  · simp only [contract,witness,second,Fin.zero_eq_mk,ite_true]
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_ne_last]
    ring
  · have hlast : (0:Fin (c+1)) ≠ Fin.last c := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [contract,witness,second,Fin.sum_univ_succ,hlast,pow_two]
  · have hlast : (0:Fin (c+1)) ≠ Fin.last c := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [contract,witness,second,Fin.sum_univ_succ,hlast]
  · simp only [contract,witness,second,Fin.isValue,Fin.reduceFinMk,ite_false]
    rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc_ne_last]

theorem witness_annihilates (c : ℕ) (hc : 3 ≤ c) :
    ∀ f ∈ dict c, realPair (witness c) f (fun j => (second c j : ℝ)) = 0 := by
  classical
  intro f hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  have hh : pair (contract (witness c) (second c)) (fun j => (chain c i j : ℝ)) = 0 := by
    unfold pair
    fin_cases i <;> simp [Fin.sum_univ_succ,chain,contract_witness c hc] <;> ring
  rw [pair_contract_eq_tensorPair] at hh
  exact hh

theorem witness_detects (c : ℕ) (hc : 3 ≤ c) :
    tensorPair (witness c) target (fun j => (second c j : ℚ)) = 1 := by
  rw [← pair_contract_eq_tensorPair]
  simp [pair,target,Fin.sum_univ_succ,contract_witness c hc]

theorem second_hull_all (c : ℕ) (H : ℝ) :
    Fourier.Hull H ({second c} : Finset (Fin (c+1) → ℤ)) (fun j => (second c j : ℚ)) := by
  intro l hl hAnn
  change (∑ i, (l i : ℚ)*(second c i : ℚ)) = 0
  exact_mod_cast hAnn _ (mem_singleton_self _)

/-- Any real exponent below k eventually lies strictly below the threshold c^k
at output height c+1. The integer c may be chosen as large as desired. -/
theorem subpower_threshold (k N : ℕ) (p : ℝ) (hp : p < k) :
    ∃ c : ℕ, N ≤ c ∧ 1 ≤ c ∧ ((c:ℝ)+1)^p < (c:ℝ)^k := by
  let d : ℝ := (k:ℝ)-p
  have hd : 0 < d := sub_pos.mpr hp
  obtain ⟨c,hc⟩ := exists_nat_gt (((2:ℝ)^k) ^ d⁻¹ + N + 2)
  have hroot : 0 ≤ ((2:ℝ)^k) ^ d⁻¹ := by positivity
  have hc1 : 1 ≤ c := by exact_mod_cast (show (1:ℝ) ≤ c by linarith)
  have hcN : N ≤ c := by exact_mod_cast (show (N:ℝ) ≤ c by linarith)
  have hpow : (2:ℝ)^k < ((c:ℝ)+1)^d := by
    have h := Real.rpow_lt_rpow hroot (show ((2:ℝ)^k)^d⁻¹ < (c:ℝ)+1 by linarith) hd
    rw [Real.rpow_inv_rpow (by positivity) (ne_of_gt hd)] at h
    exact h
  have hm : 0 < (c:ℝ)+1 := by positivity
  have h1 := mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hm p)
  have he : ((c:ℝ)+1)^p * ((c:ℝ)+1)^d = ((c:ℝ)+1)^k := by
    rw [← Real.rpow_add hm,show p+d=(k:ℝ) by dsimp [d]; ring,Real.rpow_natCast]
  rw [he] at h1
  have h2 : ((c:ℝ)+1)^k ≤ (2:ℝ)^k * (c:ℝ)^k := by
    rw [← mul_pow]
    gcongr
    exact_mod_cast (show c+1 ≤ 2*c by omega)
  exact ⟨c,hcN,hc1,(lt_of_mul_lt_mul_right (h1.trans_le (by simpa only [mul_comm] using h2)) (by positivity : 0 ≤ (2:ℝ)^k))⟩

/-- The two-factor arithmetic class has an optimal cubic exponent: every p<3
fails already for an integral target and a singleton exact second dictionary. -/
theorem cubic_lower_sharp (p : ℝ) (hp : p < 3) : ∃ c : ℕ, 3 ≤ c ∧
    Fourier.Hull (((c:ℝ)+1)^p) (dict c) target ∧
    (∀ H : ℝ, Fourier.Hull H ({second c} : Finset (Fin (c+1) → ℤ)) (fun j => (second c j : ℚ))) ∧
    (∀ f ∈ dict c, realPair (witness c) f (fun j => (second c j : ℝ)) = 0) ∧
    tensorPair (witness c) target (fun j => (second c j : ℚ)) = 1 ∧
    (∀ i j, |(witness c i j : ℝ)| ≤ (c:ℝ)+1) ∧
    (∀ f ∈ dict c, Bounded (c+1:ℝ) f) ∧ Bounded (c+1:ℝ) (second c) := by
  obtain ⟨c,hc,hc1,hp'⟩ := subpower_threshold 3 3 p (by exact_mod_cast hp)
  exact ⟨c,hc,near_below_cube c hc1 _ hp',second_hull_all c,witness_annihilates c hc,witness_detects c hc,
    witness_bound c,chain_bound c hc1,second_bound c⟩

#print axioms subpower_threshold
#print axioms cubic_lower_sharp
#print axioms near_below_cube
#print axioms contract_witness
#print axioms witness_annihilates
#print axioms witness_detects
end Nightfall.GLN.Optimal
