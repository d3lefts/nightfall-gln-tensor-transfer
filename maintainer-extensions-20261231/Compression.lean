module
public import FullTransfer
public import GLNMatrixAdapter
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
namespace Nightfall.GLN
open Finset Fourier Kronecker
open scoped BigOperators
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K] [CharZero K]

theorem compress_hull (G : Finset (ι → ℤ)) :
    ∃ G₀ : Finset (ι → ℤ), G₀ ⊆ G ∧ G₀.card ≤ Fintype.card ι ∧
      ∀ (H : ℝ) (U : ι → K), Hull H G U ↔ Hull H G₀ U := by
  classical
  obtain ⟨B,hB,hcard,hspan,_⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (ofInt ℝ '' (G : Set (ι → ℤ)))
  let G₀ := G.filter (fun g => ofInt ℝ g ∈ B)
  have he : G₀.image (ofInt ℝ) = B := by
    ext b
    constructor
    · intro hb
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp hg).2
    · intro hb
      obtain ⟨g,hg,rfl⟩ := hB (show b ∈ (B : Set _) from hb)
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hb⟩,rfl⟩
  have hinj : Function.Injective (ofInt ℝ : (ι → ℤ) → ι → ℝ) := by
    intro x y h
    funext i
    have hi := congrFun h i
    change (x i : ℝ) = (y i : ℝ) at hi
    exact_mod_cast hi
  have hbound : G₀.card ≤ Fintype.card ι := by
    rw [← Finset.card_image_of_injective G₀ hinj,he,hcard,← Module.finrank_fintype_fun_eq_card (R := ℝ)]
    exact Submodule.finrank_le _
  refine ⟨G₀,Finset.filter_subset _ _,hbound,?_⟩
  intro H U
  constructor
  · intro h L hL ha
    apply h L hL
    intro g hg
    have hmem : ofInt ℝ g ∈ Submodule.span ℝ (B : Set (ι → ℝ)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨g,hg,rfl⟩
    have hzall : ∀ v ∈ Submodule.span ℝ (B : Set (ι → ℝ)), ∑ i, (L i : ℝ) * v i = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        have hv' : v ∈ G₀.image (ofInt ℝ) := by rw [he]; exact hv
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv'
        have h₀ := ha w hw
        change ∑ i, (L i : ℝ) * (w i : ℝ) = 0
        exact_mod_cast h₀
      | zero => simp
      | add x y hx hy ihx ihy => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,ihx,ihy,add_zero]
      | smul a x hx ih =>
        simp only [Pi.smul_apply,smul_eq_mul]
        calc
          (∑ i, (L i : ℝ)*(a*x i)) = a*(∑ i,(L i : ℝ)*x i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = 0 := by rw [ih,mul_zero]
    have hz := hzall _ hmem
    change ∑ i, (L i : ℝ) * (g i : ℝ) = 0 at hz
    exact_mod_cast hz
  · intro h L hL ha
    exact h L hL (fun g hg => ha g (Finset.filter_subset _ _ hg))

theorem tensor_asymmetric_cardinality_free
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^10) G U) :
    tensorPair L T U = 0 := by
  obtain ⟨G₀,hsub,hcard,hHull⟩ := compress_hull (K := K) G
  exact tensor_asymmetric_field L F G₀ T U m hm hI hJ
    ((Nat.cast_le.mpr hcard).trans hJ) hL hF
    (fun g hg => hG g (hsub hg))
    (fun f hf g hg => hzero f hf g (hsub hg)) hT ((hHull _ _).mp hU)

theorem hull_tensor_asymmetric_cardinality_free
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (D : Finset (ι × κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hD : ∀ f ∈ F, ∀ g ∈ G, (fun p : ι × κ => f p.1 * g p.2) ∈ D)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^10) G U) :
    Fourier.Hull m D (fun p => T p.1 * U p.2) := by
  classical
  intro L hL hAnn
  let L' : ι → κ → ℤ := fun i j => L (i,j)
  have hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L' f (fun j => (g j : ℝ)) = 0 := by
    intro f hf g hg
    have h₀ := hAnn _ (hD f hf g hg)
    have h₁ : (∑ p : ι × κ, (L p : ℝ) * ((f p.1 : ℝ) * (g p.2 : ℝ))) = 0 := by
      exact_mod_cast h₀
    rw [Fintype.sum_prod_type] at h₁
    unfold realPair L'
    simpa only [mul_assoc] using h₁
  have ht := tensor_asymmetric_cardinality_free L' F G T U m hm hI hJ (fun i j => hL (i,j))
    hF hG hzero hT hU
  rw [Fintype.sum_prod_type]
  unfold tensorPair L' at ht
  simpa only [mul_assoc] using ht

theorem near_kronecker_asymmetric_cardinality_free :
    ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^4) F T → NearMatrix (m^10) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by
  classical
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 bF bF' hG hT hT'
  have a := (nearMatrix_iff_hull (.refl _)).1 hT
  have b := (nearMatrix_iff_hull (.refl _)).1 hT'
  refine (nearMatrix_iff_hull (Equiv.prodProdProdComm α β α' β')).2 ?_
  refine hull_tensor_asymmetric_cardinality_free
    (F.image fun f (i : α × β) => f i.1 i.2)
    (F'.image fun f (i : α' × β') => f i.1 i.2)
    (G.image fun g (p : (α × β) × (α' × β')) => g (p.1.1,p.2.1) (p.1.2,p.2.2))
    (fun i => T i.1 i.2) (fun i => T' i.1 i.2) m hm h1 h2
    ?_ ?_ ?_ a b
  · exact Finset.forall_mem_image.2 fun f hf i => bF f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf i => bF' f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩

#print axioms Nightfall.GLN.near_kronecker_asymmetric_cardinality_free
#print axioms Nightfall.GLN.compress_hull
#print axioms Nightfall.GLN.tensor_asymmetric_cardinality_free
end Nightfall.GLN
