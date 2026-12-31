import ArithmeticAdapter
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Robust
variable {ι κ τ K : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [Field K] [CharZero K]

/-- Exact flagship erasure condition: if fewer than q offers disappear, ordinary
GLN annihilator recovery still holds on the remaining affordable dictionary. -/
theorem robust_erasure (F E : Finset (ι → ℤ)) (H : ℝ) (q : ℕ) (T : ι → K)
    (hE : E.card < q) (hT : RobustHull H q F T) : Fourier.Hull H (F \ E) T := by
  classical
  intro L hL hAnn
  by_contra hn
  have hc := hT L hL hn
  change q ≤ (F.filter (fun f => pair L (fun i => (f i : K)) ≠ 0)).card at hc
  have hsub : (F.filter (fun f => pair L (fun i => (f i : K)) ≠ 0)) ⊆ E := by
    intro f hf
    by_contra hnot
    have hp := mem_filter.mp hf
    have hz := hAnn f (mem_sdiff.mpr ⟨hp.1,hnot⟩)
    exact hp.2 (by simpa [pair] using (show ((∑ i,L i*f i : ℤ):K) = 0 by rw [hz]; simp))
  exact (not_le_of_gt hE) (hc.trans (card_le_card hsub))

/-- Indexed tensor offers are robust against arbitrary deletion of qF*qG-1 pairs,
even if pair products collide as matrices. Deduplication only occurs afterwards. -/
theorem arithmetic_tensor_erasure
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (E : Finset ((ι → ℤ) × (κ → ℤ)))
    (T : ι → K) (U : κ → K) (m : ℝ) (qF qG : ℕ) (a : τ → K) (t : τ → ι → ℤ)
    (hm : 2 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hG : ∀ g ∈ G, Bounded m g) (ht : ∀ k, Bounded m (t k))
    (hcoord : ∀ i, T i = ∑ k,a k*(t k i : K)) (ha : LinearIndependent ℚ a)
    (hT : RobustHull (m^3) qF F T) (hU : RobustHull (m^3) qG G U)
    (hE : E.card < qF*qG) :
    Fourier.Hull m (((F ×ˢ G) \ E).image (fun (fg : (ι → ℤ) × (κ → ℤ)) (p : ι × κ) => fg.1 p.1 * fg.2 p.2))
      (fun p => T p.1*U p.2) := by
  classical
  intro L hL hAnn
  let L' : ι → κ → ℤ := fun i j => L (i,j)
  have hU' : RobustHull (Fintype.card ι * (m*m)) qG G U := by
    intro r hr hne
    exact hU r (fun j => (hr j).trans (by calc
      (Fintype.card ι : ℝ)*(m*m) ≤ m*(m*m) := by gcongr
      _ = m^3 := by ring)) hne
  have hfin : tensorPair L' T U = 0 := by
    by_contra hn
    have hc := arithmetic_robust_tensor F G T U L' m m qF qG a t hm (by linarith) hJ
      (fun i j => hL (i,j)) hG ht hcoord ha hT hU' hn
    unfold tensorDetectCount at hc
    have hsub : ((F ×ˢ G).filter fun p => tensorPair (K:=ℚ) L' (fun i => (p.1 i : ℚ)) (fun j => (p.2 j : ℚ)) ≠ 0) ⊆ E := by
      intro p hp
      by_contra hnot
      have hp' := mem_filter.mp hp
      have hpMem := mem_sdiff.mpr ⟨hp'.1,hnot⟩
      have ha0 := hAnn _ (mem_image_of_mem _ hpMem)
      have hc0 : (∑ ij : ι × κ, (L ij : ℚ)*((p.1 ij.1 : ℚ)*(p.2 ij.2 : ℚ))) = 0 := by exact_mod_cast ha0
      rw [Fintype.sum_prod_type] at hc0
      exact hp'.2 (by simpa [tensorPair,L',mul_assoc] using hc0)
    exact (not_le_of_gt hE) (hc.trans (card_le_card hsub))
  rw [Fintype.sum_prod_type]
  simpa [tensorPair,L',mul_assoc] using hfin

/-- At price caps A and B, multiplicative robust recovery survives qF*qG-1
arbitrary tagged erasures at the combined cap A+B. -/
theorem priced_arithmetic_tensor_erasure
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (E : Finset ((ι → ℤ) × (κ → ℤ)))
    (cF : (ι → ℤ) → ℝ) (cG : (κ → ℤ) → ℝ) (A B : ℝ)
    (T : ι → K) (U : κ → K) (m : ℝ) (qF qG : ℕ) (a : τ → K) (t : τ → ι → ℤ)
    (hm : 2 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hG : ∀ g ∈ G, Bounded m g) (ht : ∀ k, Bounded m (t k))
    (hcoord : ∀ i, T i = ∑ k,a k*(t k i : K)) (ha : LinearIndependent ℚ a)
    (hT : RobustHull (m^3) qF (F.filter fun f => cF f ≤ A) T)
    (hU : RobustHull (m^3) qG (G.filter fun g => cG g ≤ B) U)
    (hE : E.card < qF*qG) :
    Fourier.Hull m ((((F ×ˢ G).filter fun fg => cF fg.1+cG fg.2 ≤ A+B) \ E).image
      (fun (fg : (ι → ℤ) × (κ → ℤ)) (p : ι × κ) => fg.1 p.1 * fg.2 p.2)) (fun p => T p.1*U p.2) := by
  classical
  have hh := arithmetic_tensor_erasure (F.filter fun f => cF f ≤ A) (G.filter fun g => cG g ≤ B) E T U m qF qG a t hm hI hJ
    (fun g hg => hG g (mem_filter.mp hg).1) ht hcoord ha hT hU hE
  intro L hL hAnn
  apply hh L hL
  intro f hf
  apply hAnn f
  obtain ⟨fg,hfg,rfl⟩ := mem_image.mp hf
  apply mem_image_of_mem
  have hhfg := mem_sdiff.mp hfg
  have hfg' := mem_product.mp hhfg.1
  have hf1 := mem_filter.mp hfg'.1
  have hg1 := mem_filter.mp hfg'.2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hf1.1,hg1.1⟩,add_le_add hf1.2 hg1.2⟩,hhfg.2⟩

#print axioms robust_erasure
#print axioms arithmetic_tensor_erasure
#print axioms priced_arithmetic_tensor_erasure
end Nightfall.GLN.Robust
