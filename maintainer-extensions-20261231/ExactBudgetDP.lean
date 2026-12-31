import ResilientProduct
open Finset
open scoped NNReal
namespace Nightfall.GLN.Robust

/-- Supremum of the attainable nonnegative values at a budget cap, zero if no
feasible configuration exists. -/
noncomputable def capMax {α : Type*} (A : Finset α) (c : α → ℕ) (w : α → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (A.filter fun a => c a ≤ k).sup w

/-- Exact max-product budget convolution. This identity is the global dynamic
programming recurrence for the shared erasure-budget product formula. -/
theorem capMax_product {α β : Type*} (A : Finset α) (B : Finset β)
    (ca : α → ℕ) (cb : β → ℕ) (wa : α → ℝ≥0) (wb : β → ℝ≥0) (k : ℕ) :
    capMax (A ×ˢ B) (fun p => ca p.1 + cb p.2) (fun p => wa p.1 * wb p.2) k =
      (range (k+1)).sup (fun h => capMax A ca wa (k-h) * capMax B cb wb h) := by
  classical
  unfold capMax
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    obtain ⟨hp,hcost⟩ := mem_filter.mp hx
    change ca x.1 + cb x.2 ≤ k at hcost
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have h1 : cb x.2 ∈ range (k+1) := mem_range.mpr (by omega)
    have ha' : x.1 ∈ A.filter (fun a => ca a ≤ k-cb x.2) := mem_filter.mpr ⟨ha,by omega⟩
    have hb' : x.2 ∈ B.filter (fun b => cb b ≤ cb x.2) := mem_filter.mpr ⟨hb,le_rfl⟩
    exact (mul_le_mul' (Finset.le_sup ha') (Finset.le_sup hb')).trans (Finset.le_sup (f:=fun h => (A.filter fun a => ca a ≤ k-h).sup wa * (B.filter fun b => cb b ≤ h).sup wb) h1)
  · apply Finset.sup_le
    intro h hh
    have hk : h ≤ k := by have := mem_range.mp hh; omega
    by_cases ha : (A.filter fun a => ca a ≤ k-h).Nonempty
    · by_cases hb : (B.filter fun b => cb b ≤ h).Nonempty
      · obtain ⟨a,ha',hma⟩ := Finset.exists_mem_eq_sup _ ha wa
        obtain ⟨b,hb',hmb⟩ := Finset.exists_mem_eq_sup _ hb wb
        rw [hma,hmb]
        obtain ⟨ha0,hac⟩ := mem_filter.mp ha'
        obtain ⟨hb0,hbc⟩ := mem_filter.mp hb'
        have hp : (a,b) ∈ (A ×ˢ B).filter (fun p => ca p.1 + cb p.2 ≤ k) := mem_filter.mpr ⟨mem_product.mpr ⟨ha0,hb0⟩,by change ca a + cb b ≤ k; omega⟩
        exact Finset.le_sup (f:=fun p => wa p.1*wb p.2) hp
      · rw [Finset.not_nonempty_iff_eq_empty.mp hb,Finset.sup_empty]
        change (_ : ℝ≥0)*0 ≤ _
        simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.sup_empty]
      change (0:ℝ≥0)*_ ≤ _
      simp

/-- Take or omit one new affordable summand. This is the exact 0-1
knapsack recurrence at an archimedean place, including zero-demand terms. -/
theorem capMax_add_item {α : Type*} (A : Finset α) (ca : α → ℕ) (wa : α → ℝ≥0)
    (q k : ℕ) (w : ℝ≥0) (hzero : ∃ a ∈ A, ca a = 0) :
    capMax (A ×ˢ (univ : Finset Bool)) (fun p => ca p.1 + if p.2 then q else 0)
      (fun p => wa p.1 + if p.2 then w else 0) k =
      max (capMax A ca wa k) (if q ≤ k then capMax A ca wa (k-q)+w else 0) := by
  classical
  unfold capMax
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have hp' := mem_filter.mp hp
    have hA := (mem_product.mp hp'.1).1
    have hcost := hp'.2
    change ca p.1 + (if p.2 then q else 0) ≤ k at hcost
    cases h : p.2 with
    | false =>
      have hc : ca p.1 ≤ k := by simpa [h] using hcost
      have hf : p.1 ∈ A.filter (fun a => ca a ≤ k) := mem_filter.mpr ⟨hA,hc⟩
      simp only [h,Bool.false_eq_true,ite_false,add_zero]
      exact le_max_of_le_left (Finset.le_sup (f:=wa) hf)
    | true =>
      have hc : ca p.1 + q ≤ k := by simpa [h] using hcost
      have hq : q ≤ k := by omega
      have hf : p.1 ∈ A.filter (fun a => ca a ≤ k-q) := mem_filter.mpr ⟨hA,by omega⟩
      simp only [h,ite_true,hq]
      exact le_max_of_le_right (add_le_add (Finset.le_sup (f:=wa) hf) le_rfl)
  · apply max_le
    · apply Finset.sup_le
      intro a ha
      obtain ⟨hA,hcost⟩ := mem_filter.mp ha
      have hp : (a,false) ∈ (A ×ˢ (univ : Finset Bool)).filter (fun p => ca p.1 + (if p.2 then q else 0) ≤ k) := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hA,mem_univ _⟩,?_⟩
        simpa using hcost
      simpa using (Finset.le_sup (f:=fun p : α × Bool => wa p.1 + if p.2 then w else 0) hp)
    · by_cases hq : q ≤ k
      · rw [if_pos hq]
        obtain ⟨a,ha,hca⟩ := hzero
        have hne : (A.filter fun a => ca a ≤ k-q).Nonempty := ⟨a,mem_filter.mpr ⟨ha,by simp [hca]⟩⟩
        obtain ⟨a,ha,hmax⟩ := Finset.exists_mem_eq_sup _ hne wa
        rw [hmax]
        obtain ⟨hA,hcost⟩ := mem_filter.mp ha
        have hp : (a,true) ∈ (A ×ˢ (univ : Finset Bool)).filter (fun p => ca p.1 + (if p.2 then q else 0) ≤ k) := by
          refine mem_filter.mpr ⟨mem_product.mpr ⟨hA,mem_univ _⟩,?_⟩
          change ca a + (if true then q else 0) ≤ k
          simp only [ite_true]
          omega
        simpa using (Finset.le_sup (f:=fun p : α × Bool => wa p.1 + if p.2 then w else 0) hp)
      · simp [hq]

#print axioms capMax_product
#print axioms capMax_add_item
end Nightfall.GLN.Robust
