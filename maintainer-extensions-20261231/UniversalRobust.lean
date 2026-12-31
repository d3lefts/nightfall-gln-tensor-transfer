import RobustPrices
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Robust
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K] [CharZero K]

/-- If fewer than qF+qG-1 pairs are bad, all can be covered by fewer than
qF rows and fewer than qG columns. This is sharp for a matching. -/
theorem cover_small_relation {α β : Type*} (S : Finset (α × β)) (qF qG : ℕ)
    (hF : 0 < qF) (hG : 0 < qG) (hS : S.card < qF+qG-1) :
    ∃ (A : Finset α) (B : Finset β), A.card < qF ∧ B.card < qG ∧
      ∀ p ∈ S, p.1 ∈ A ∨ p.2 ∈ B := by
  classical
  let n := min S.card (qF-1)
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq (min_le_left S.card (qF-1))
  let A := D.image Prod.fst
  let B := (S \ D).image Prod.snd
  have ha : A.card < qF := by
    have hc : A.card ≤ D.card := card_image_le
    have hle := min_le_right S.card (qF-1)
    omega
  have hb : B.card < qG := by
    have hc : B.card ≤ (S \ D).card := card_image_le
    rw [card_sdiff_of_subset hD,hcard] at hc
    omega
  refine ⟨A,B,ha,hb,fun p hp => ?_⟩
  by_cases hd : p ∈ D
  · exact Or.inl (mem_image_of_mem Prod.fst hd)
  · exact Or.inr (mem_image_of_mem Prod.snd (mem_sdiff.mpr ⟨hp,hd⟩))

/-- Universal robust continuation of the arbitrary-target GLN 4/7 theorem.
No algebraic coordinate-height or rank hypothesis. -/
theorem universal_robust_tensor47 (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ)
    (hqF : 0 < qF) (hqG : 0 < qG)
    (hm : 2 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hF : ∀ f ∈ F, Bounded m f) (hG : ∀ g ∈ G, Bounded m g)
    (hT : RobustHull (m^4) qF F T) (hU : RobustHull (m^7) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF+qG-1 ≤ tensorDetectCount F G L := by
  classical
  by_contra! hlt
  let S := ((F ×ˢ G).filter fun p => tensorPair (K:=ℚ) L (fun i => (p.1 i : ℚ)) (fun j => (p.2 j : ℚ)) ≠ 0)
  obtain ⟨A,B,hA,hB,hcover⟩ := cover_small_relation S qF qG hqF hqG hlt
  have hz : ∀ f ∈ F \ A, ∀ g ∈ G \ B, realPair L f (fun j => (g j : ℝ)) = 0 := by
    intro f hf g hg
    by_contra hn
    have hf' := mem_sdiff.mp hf
    have hg' := mem_sdiff.mp hg
    have hcast : tensorPair (K:=ℚ) L (fun i => (f i : ℚ)) (fun j => (g j : ℚ)) ≠ 0 := by
      intro hq
      apply hn
      have hI0 : (∑ i,∑ j,L i j*f i*g j : ℤ) = 0 := by
        exact_mod_cast (show ((∑ i,∑ j,L i j*f i*g j : ℤ):ℚ)=0 by simpa [tensorPair] using hq)
      simpa [realPair] using (show ((∑ i,∑ j,L i j*f i*g j : ℤ):ℝ)=0 by rw [hI0]; simp)
    have hp : (f,g) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨hf'.1,hg'.1⟩,hcast⟩
    exact (hcover (f,g) hp).elim hf'.2 hg'.2
  exact hneq (tensor_asymmetric_cardinality_free7 L (F\A) (G\B) T U m hm hI hJ hL
    (fun f hf => hF f (mem_sdiff.mp hf).1) (fun g hg => hG g (mem_sdiff.mp hg).1) hz
    (robust_erasure F A _ qF T hA hT) (robust_erasure G B _ qG U hB hU))

#print axioms cover_small_relation
#print axioms universal_robust_tensor47
end Nightfall.GLN.Robust
