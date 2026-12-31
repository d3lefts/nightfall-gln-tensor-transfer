import ArithmeticRobust
import Arithmetic7

open scoped BigOperators
namespace Nightfall.GLN
open Finset Fourier Kronecker Robust
variable {ι κ τ K : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [Field K] [CharZero K]

theorem hull_tensor_arithmetic3
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (D : Finset (ι × κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ) (a : τ → K) (t : τ → ι → ℤ)
    (hm : 2 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hG : ∀ g ∈ G, Bounded m g)
    (hD : ∀ f ∈ F, ∀ g ∈ G, (fun p : ι × κ => f p.1 * g p.2) ∈ D)
    (ht : ∀ k, Bounded m (t k)) (hcoord : ∀ i, T i = ∑ k, a k * (t k i : K))
    (ha : LinearIndependent ℚ a)
    (hT : Fourier.Hull (m^3) F T) (hU : Fourier.Hull (m^3) G U) :
    Fourier.Hull m D (fun p => T p.1 * U p.2) := by
  classical
  intro L hL hAnn
  let L' : ι → κ → ℤ := fun i j => L (i,j)
  have hzero : ∀ f ∈ F, ∀ g ∈ G, tensorPair (K:=ℚ) L' (fun i => (f i : ℚ)) (fun j => (g j : ℚ)) = 0 := by
    intro f hf g hg
    have h0 := hAnn _ (hD f hf g hg)
    have hc : (∑ p : ι × κ, (L p : ℚ) * ((f p.1 : ℚ) * (g p.2 : ℚ))) = 0 := by exact_mod_cast h0
    rw [Fintype.sum_prod_type] at hc
    simpa [tensorPair,L',mul_assoc] using hc
  have hU' : Fourier.Hull (Fintype.card ι * (m*m)) G U := hU.mono (by calc
    (Fintype.card ι : ℝ)*(m*m) ≤ m*(m*m) := by gcongr
    _ = m^3 := by ring)
  have hfinal : tensorPair L' T U = 0 := by
    by_contra hn
    have hc := arithmetic_robust_tensor F G T U L' m m 1 1 a t hm (by linarith) hJ
      (fun i j => hL (i,j)) hG ht hcoord ha ((robust_one_iff _ _ _).mpr hT) ((robust_one_iff _ _ _).mpr hU') hn
    unfold tensorDetectCount at hc
    have hcard : ((F ×ˢ G).filter fun p => tensorPair (K:=ℚ) L' (fun i => (p.1 i : ℚ)) (fun j => (p.2 j : ℚ)) ≠ 0) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hne
      obtain ⟨p,hp⟩ := hne
      have hp' := mem_filter.mp hp
      have hfg := mem_product.mp hp'.1
      exact hp'.2 (hzero p.1 hfg.1 p.2 hfg.2)
    rw [hcard] at hc
    simp at hc
  rw [Fintype.sum_prod_type]
  simpa [tensorPair,L',mul_assoc] using hfinal

/-- A bounded integer-coordinate model over any rationally independent family.
The scaling may be arbitrary since the basis elements themselves are unrestricted. -/
def HasArithmeticCoordinates {α β K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]
    (m : ℝ) (S : Matrix α β K) : Prop :=
    ∃ (τ : Type) (_ : Fintype τ) (a : τ → K) (t : τ → Matrix α β ℤ),
      LinearIndependent ℚ a ∧ (∀ k, BddMatrix m (t k)) ∧
      ∀ i j, S i j = ∑ k, a k*(t k i j : K)

theorem near_kronecker_arithmetic3
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
    {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
    {T : Matrix α β K} {T' : Matrix α' β' K}
    (hm : 2 ≤ m) (h1 : Fintype.card (α × β) ≤ m) (h2 : Fintype.card (α' × β') ≤ m)
    (bF' : ∀ f ∈ F', BddMatrix m f) (hG : ∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G)
    (hcoord : HasArithmeticCoordinates m T)
    (hT : NearMatrix (m^3) F T) (hT' : NearMatrix (m^3) F' T') : NearMatrix m G (T ⊗ₖ T') := by
  classical
  obtain ⟨τ,_,a,t,ha,ht,hcoord⟩ := hcoord
  have h₁ := (nearMatrix_iff_hull (.refl _)).1 hT
  have h₂ := (nearMatrix_iff_hull (.refl _)).1 hT'
  refine (nearMatrix_iff_hull (Equiv.prodProdProdComm α β α' β')).2 ?_
  refine hull_tensor_arithmetic3
    (F.image fun f (i : α × β) => f i.1 i.2)
    (F'.image fun f (i : α' × β') => f i.1 i.2)
    (G.image fun g (p : (α × β) × (α' × β')) => g (p.1.1,p.2.1) (p.1.2,p.2.2))
    (fun i => T i.1 i.2) (fun i => T' i.1 i.2) m a (fun k p => t k p.1 p.2) hm h1 h2
    ?_ ?_ (fun k p => ht k p.1 p.2) (fun p => hcoord p.1 p.2) ha h₁ h₂
  · exact Finset.forall_mem_image.2 fun f hf i => bF' f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩

#print axioms near_kronecker_arithmetic3
end Nightfall.GLN
