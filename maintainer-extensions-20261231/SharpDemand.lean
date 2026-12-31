import SharpTransfer
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Optimal
open Robust

/-- A finite bank of scalar offers with exactly q live tags. -/
def scalarOffers (M q : ℕ) (j : Fin M) (_ : Unit) : ℤ := if j.val<q then 1 else 0

theorem tag_count_prefix (M q : ℕ) (hq : q≤M) :
    ((univ : Finset (Fin M)).filter fun f => f.val<q).card=q := by
  by_cases h : q=M
  · subst M
    simp
  · have hq' : q<M := lt_of_le_of_ne hq h
    have he : ((univ : Finset (Fin M)).filter fun f => f.val<q) = Iio (⟨q,hq'⟩ : Fin M) := by
      ext f
      simp [Fin.lt_def]
    rw [he,Fin.card_Iio]

theorem scalar_robust (M q : ℕ) (hq : q≤M) (H : ℝ) :
    TagRobust H q (scalarOffers M q) (fun _ : Unit => (1:ℚ)) := by
  classical
  intro l hl hn
  have hl0 : (l ():ℚ) ≠ 0 := by simpa [pair] using hn
  unfold tagCount
  rw [Finset.card_filter]
  calc
    q = ∑ j : Fin M, if j.val<q then 1 else 0 := by rw [← Finset.card_filter,tag_count_prefix M q hq]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j.val<q
      · simp [pair,scalarOffers,h,hl0]
      · simp [h]

/-- The multiplicative bound cannot be increased for any finite demand vector.
All scalar targets are exact and all tagged offers are 0 or 1. -/
theorem scalar_multi_demand_exact (n M : ℕ) (q : Fin (n+1) → ℕ) (hq : ∀ j,q j≤M) :
    tagCount (fun p : Fin (n+1) → Fin M => multiEval (ι:=Unit) (fun _ => (1:ℤ)) (fun j i => (scalarOffers M (q j) (p j) i : ℚ))) = ∏ j,q j := by
  classical
  let b (j : Fin (n+1)) (f : Fin M) : ℕ := if f.val<q j then 1 else 0
  have hb (j : Fin (n+1)) : (∑ f : Fin M,b j f) = q j := by
    dsimp [b]
    rw [← Finset.card_filter,tag_count_prefix M (q j) (hq j)]
  have hval (p : Fin (n+1) → Fin M) :
      multiEval (ι:=Unit) (fun _ => (1:ℤ)) (fun j i => (scalarOffers M (q j) (p j) i : ℚ)) = (∏ j,b j (p j):ℕ) := by
    simp [multiEval,scalarOffers,b]
  have he (p : Fin (n+1) → Fin M) : (if multiEval (ι:=Unit) (fun _ => (1:ℤ)) (fun j i => (scalarOffers M (q j) (p j) i : ℚ)) ≠ 0 then 1 else 0 : ℕ) = ∏ j,b j (p j) := by
    rw [hval]
    by_cases h : ∀ j, (p j).val<q j
    · simp [b,h]
    · push Not at h
      obtain ⟨j,hj⟩ := h
      have hz : ∏ j,b j (p j)=0 := Finset.prod_eq_zero (mem_univ j) (by simp [b,hj])
      simp [hz]
  unfold tagCount
  rw [Finset.card_filter]
  calc
    _ = ∑ p : Fin (n+1) → Fin M, ∏ j,b j (p j) := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : multiEval (ι:=Unit) (fun _ => (1:ℤ)) (fun j i => (scalarOffers M (q j) (p j) i : ℚ)) ≠ 0
      · simpa [h] using he p
      · simpa [h] using he p
    _ = _ := by rw [← Fintype.prod_sum]; simp_rw [hb]

#print axioms scalar_robust
#print axioms scalar_multi_demand_exact
end Nightfall.GLN.Optimal
