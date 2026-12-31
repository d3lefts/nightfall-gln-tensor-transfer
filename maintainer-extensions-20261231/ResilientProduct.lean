import VariableHeight
import AffordableRecovery

open Finset
open scoped BigOperators NNReal
namespace Nightfall.GLN.Robust
variable {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P] [DecidableEq P]
variable {I : P → Type} [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]

/-- Local robust certificates may use tagged offers, then deduplicate surviving matrices.
The demand is a count of tag deletions, not a count of distinct matrix values. -/
def MatrixSurvival {J : Type} [DecidableEq J] (B : ℝ) (q : ℕ)
    (F : Finset J) (material : J → Matrix α β ℤ) (T : Matrix α β K) : Prop :=
  ∀ E : Finset J, E.card < q → NearMatrix B ((F \ E).image material) T

/-- The preceding 3H arithmetic robustness result supplies the tagged local
MatrixSurvival hypothesis required by the product formula. -/
theorem arithmetic_tensor_matrix_survival
    {α' β' τ : Type} [Fintype α'] [Fintype β'] [Fintype τ] [CharZero K]
    (F : Finset (α × β → ℤ)) (G : Finset (α' × β' → ℤ))
    (T : Matrix α β K) (U : Matrix α' β' K) (m : ℝ) (qF qG : ℕ)
    (a : τ → K) (t : τ → α × β → ℤ)
    (hm : 2 ≤ m) (hI : (Fintype.card (α × β) : ℝ) ≤ m) (hJ : (Fintype.card (α' × β') : ℝ) ≤ m)
    (hG : ∀ g ∈ G, Bounded m g) (ht : ∀ k, Bounded m (t k))
    (hcoord : ∀ i : α × β, T i.1 i.2 = ∑ k,a k*(t k i : K)) (ha : LinearIndependent ℚ a)
    (hT : RobustHull (m^3) qF F (fun i => T i.1 i.2))
    (hU : RobustHull (m^3) qG G (fun i => U i.1 i.2)) :
    MatrixSurvival m (qF*qG) (F ×ˢ G)
      (fun fg (i : α × α') (j : β × β') => fg.1 (i.1,j.1)*fg.2 (i.2,j.2))
      (Matrix.kroneckerMap (· * ·) T U) := by
  classical
  intro E hE
  refine (nearMatrix_iff_hull (Equiv.prodProdProdComm α β α' β')).mpr ?_
  have hh := arithmetic_tensor_erasure F G E (fun i => T i.1 i.2) (fun i => U i.1 i.2)
    m qF qG a t hm hI hJ hG ht hcoord ha hT hU hE
  intro L hL hAnn
  apply hh L hL
  intro f hf
  apply hAnn f
  obtain ⟨fg,hfg,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨_,mem_image_of_mem _ hfg,rfl⟩

/-- A global failure pattern is priced by its minimum number of local tag erasures.
If all failure patterns allowed by a common budget have product residual <1,
then recovery survives any adversarial allocation of that budget across all places
and summands, including configurations where individual demands are much smaller
than the total budget. -/
theorem knapsack_resilient_product_formula
    {J : ∀ p, I p → Type} [∀ p i, DecidableEq (J p i)]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {M : Matrix α β K} {B X : ℝ} {N : ℝ → Matrix α β ℤ → Prop}
    (hB : 0 ≤ B) (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (S : ∀ p, I p → Matrix α β K) (F : ∀ p i, Finset (J p i))
    (material : ∀ p i, J p i → Matrix α β ℤ)
    (cost : ∀ p, I p → ℝ) (w : ∀ p, I p → ℝ≥0) (q : ∀ p, I p → ℕ) (budget : ℕ)
    (hM : ∀ p, M = ∑ i, S p i) (hOM : ∀ a b, M a b ∈ O)
    (hO : ∀ z ∈ O, z ≠ 0 → 1 ≤ ∏ p,V p z)
    (hSurvive : ∀ p i, MatrixSurvival B (q p i) (F p i) (material p i) (S p i))
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hCost : ∀ p i j, j ∈ F p i → N (cost p i) (material p i j))
    (hArch : ∀ p ∈ arch, ∀ i, B*(∑ a,∑ b,V p (S p i a b)) ≤ (w p i : ℝ))
    (hUltra : ∀ p ∉ arch, ∀ i a b, V p (S p i a b) ≤ (w p i : ℝ))
    (hStrict : ∀ failed : ∀ p, Finset (I p),
      (∀ p, failed p ⊆ affordable (cost p) X) →
      (∑ p, ∑ i ∈ failed p, q p i) ≤ budget →
      (∏ p, residualWeight (decide (p∈arch)) (w p) (affordable (cost p) X \ failed p)) < 1)
    (E : ∀ p i, Finset (J p i)) (hE : (∑ p, ∑ i, (E p i).card) ≤ budget) :
    ∃ D : Finset (Matrix α β ℤ), NearMatrix B D M ∧
      D.card ≤ ∑ p, ∑ i ∈ affordable (cost p) X, (F p i \ E p i).card ∧
      (∀ f ∈ D, N X f) ∧
      D ⊆ (univ.biUnion fun p => (affordable (cost p) X).biUnion fun i => ((F p i \ E p i).image (material p i))) := by
  classical
  let failed := fun p => (affordable (cost p) X).filter (fun i => q p i ≤ (E p i).card)
  let selected := fun p => affordable (cost p) X \ failed p
  have hfail : ∀ p, failed p ⊆ affordable (cost p) X := fun p => filter_subset _ _
  have hbudget : (∑ p, ∑ i ∈ failed p, q p i) ≤ budget := by
    apply le_trans _ hE
    apply Finset.sum_le_sum
    intro p hp
    calc
      _ ≤ ∑ i ∈ failed p, (E p i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  let saved := fun p i => ((F p i \ E p i).image (material p i))
  let mass : P → ℝ := fun p => residualWeight (decide (p∈arch)) (w p) (selected p)
  let D := univ.biUnion fun p => (selected p).biUnion (saved p)
  have hsub (p : P) (i : I p) (hi : i ∈ selected p) (f : Matrix α β ℤ) (hf : f ∈ saved p i) : f ∈ D := by
    exact mem_biUnion.mpr ⟨p,mem_univ _,mem_biUnion.mpr ⟨i,hi,hf⟩⟩
  have hNear (p : P) (i : I p) (hi : i ∈ selected p) : NearMatrix B (saved p i) (S p i) := by
    apply hSurvive p i (E p i)
    by_contra! hbad
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hbad⟩)
  have hmass (p : P) : 0 ≤ mass p := by dsimp [mass]; positivity
  have hArch' (p : P) (hp : p ∈ arch) : B*(∑ i ∈ univ \ selected p,∑ a,∑ b,V p (S p i a b)) ≤ mass p := by
    dsimp [mass,residualWeight]
    simp only [hp,decide_true,ite_true,NNReal.coe_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hArch p hp i
  have hUltra' (p : P) (hp : p ∉ arch) (i : I p) (hi : i ∉ selected p) (a : α) (b : β) : V p (S p i a b) ≤ mass p := by
    dsimp [mass,residualWeight]
    simp only [hp,decide_false,Bool.false_eq_true,ite_false]
    exact (hUltra p hp i a b).trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f:=w p) (mem_sdiff.mpr ⟨mem_univ _,hi⟩)))
  have hprodStrict : ∏ p,mass p < 1 := by
    change ∏ p, ((residualWeight (decide (p∈arch)) (w p) (affordable (cost p) X \ failed p)):ℝ) < 1
    exact_mod_cast hStrict failed hfail hbudget
  refine ⟨D,?_,?_,?_,?_⟩
  · intro ℓ hℓ hAnn
    by_contra h0
    have hkill (p : P) (i : I p) (hi : i ∈ selected p) : matrixPair ℓ (S p i) = 0 := hNear p i hi ℓ hℓ (fun f hf => hAnn f (hsub p i hi f hf))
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
          _ ≤ ∑ i ∈ univ \ selected p, B*(∑ a,∑ b,V p (S p i a b)) := Finset.sum_le_sum fun i _ => matrixPair_mass (V p) hℓ _
          _ = B*(∑ i ∈ univ \ selected p,∑ a,∑ b,V p (S p i a b)) := by rw [Finset.mul_sum]
          _ ≤ mass p := hArch' p ha
      · refine (hu p ha).sum_le_bound (hmass p) fun i hi => ?_
        exact matrixPair_ultra_mass (V p) (hu p ha) ℓ _ (hmass p) (hUltra' p ha i (mem_sdiff.mp hi).2)
    have hprod := hO (matrixPair ℓ M) (sum_mem fun a _ => sum_mem fun b _ => mul_mem (intCast_mem _ _) (hOM a b)) h0
    exact (not_lt_of_ge hprod) ((Finset.prod_le_prod₀ (fun p _ => (V p).nonneg _) (fun p _ => hp p)).trans_lt hprodStrict)
  · calc
      D.card ≤ ∑ p, ∑ i ∈ selected p, (saved p i).card := card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => card_biUnion_le)
      _ ≤ ∑ p, ∑ i ∈ selected p, (F p i \ E p i).card := Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ => card_image_le
      _ ≤ _ := Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  · intro f hf
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hf
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hfi
    exact hN ((mem_filter.mp (mem_sdiff.mp hi).1).2) (hCost p i j (mem_sdiff.mp hj).1)
  · intro f hf
    obtain ⟨p,hp,hfp⟩ := mem_biUnion.mp hf
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hfp
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hfi⟩⟩

#print axioms arithmetic_tensor_matrix_survival
#print axioms knapsack_resilient_product_formula
end Nightfall.GLN.Robust
