import UniversalRobust
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Robust
variable {ι κ τ K : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [Field K] [CharZero K]

theorem tensor_count_from_columns_bound (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (T : ι → K)
    (L : ι → κ → ℤ) (R M : ℝ) (qF qG : ℕ)
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ R) (hG : ∀ g ∈ G, Bounded M g)
    (hT : RobustHull (Fintype.card κ * (R*M)) qF F T)
    (hcnt : qG ≤ detectCount G (fun g => tensorPair L T (fun j => (g j : K)))) :
    qF * qG ≤ tensorDetectCount F G L := by
  classical
  let v (g : κ → ℤ) : K := tensorPair L T (fun j => (g j : K))
  let good := G.filter fun g => v g ≠ 0
  have hgood : qG ≤ good.card := hcnt
  have hper (g : κ → ℤ) (hg : g ∈ good) :
      qF ≤ (F.filter fun f => tensorPair (K:=ℚ) L (fun i => (f i : ℚ)) (fun j => (g j : ℚ)) ≠ 0).card := by
    have hg' : g ∈ G := (mem_filter.mp hg).1
    have hgn : v g ≠ 0 := (mem_filter.mp hg).2
    let l := contract L g
    have hb : Bounded (Fintype.card κ * (R*M)) l := by
      intro i
      exact intEval_bound (L i) g R M hR hM (hL i) (hG g hg')
    have hl : pair l T ≠ 0 := by rw [pair_contract_eq_tensorPair]; exact hgn
    have hc := hT l hb hl
    change qF ≤ (F.filter fun f => pair l (fun i => (f i : K)) ≠ 0).card at hc
    refine hc.trans (card_le_card ?_)
    intro f hf
    refine mem_filter.mpr ⟨(mem_filter.mp hf).1,?_⟩
    intro hz
    apply (mem_filter.mp hf).2
    rw [pair_contract_eq_tensorPair]
    have hzInt : (∑ i, ∑ j, L i j * f i * g j : ℤ) = 0 := by
      exact_mod_cast (show ((∑ i,∑ j,L i j*f i*g j : ℤ):ℚ)=0 by simpa [tensorPair] using hz)
    simpa [tensorPair] using (show ((∑ i,∑ j,L i j*f i*g j : ℤ):K)=0 from by rw [hzInt]; simp)
  have hsum : qF * good.card ≤ ∑ g ∈ good, (F.filter fun f => tensorPair (K:=ℚ) L (fun i => (f i : ℚ)) (fun j => (g j : ℚ)) ≠ 0).card := by
    calc
      qF * good.card = ∑ _g ∈ good, qF := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hper
  have hle : (∑ g ∈ good, (F.filter fun f => tensorPair (K:=ℚ) L (fun i => (f i : ℚ)) (fun j => (g j : ℚ)) ≠ 0).card) ≤ tensorDetectCount F G L := by
    unfold tensorDetectCount
    rw [card_filter, Finset.sum_product_right]
    simp_rw [← card_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  exact (Nat.mul_le_mul_left qF hgood).trans (hsum.trans hle)


/-- Exact per-factor height transfer, rather than a symmetric common power.
This is the inductive step for multiway arithmetic tensor recovery. -/
theorem arithmetic_robust_tensor_bound (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (T : ι → K) (U : κ → K)
    (L : ι → κ → ℤ) (R M B : ℝ) (qF qG : ℕ) (a : τ → K) (t : τ → ι → ℤ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ R) (hG : ∀ g ∈ G, Bounded M g)
    (ht : ∀ k, Bounded B (t k)) (hcoord : ∀ i, T i = ∑ k, a k * (t k i : K))
    (ha : LinearIndependent ℚ a)
    (hT : RobustHull (Fintype.card κ * (R*M)) qF F T)
    (hU : RobustHull (Fintype.card ι * (R*B)) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF * qG ≤ tensorDetectCount F G L := by
  classical
  rw [coordinate_tensor_expansion L T U a t hcoord] at hneq
  obtain ⟨k,hk,hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneq
  have hku : pair (coordinateTest L (t k)) U ≠ 0 := by
    intro hz
    exact hkn (by rw [hz,mul_zero])
  have hcnt := hU (coordinateTest L (t k)) (coordinateTest_bound L (t k) R B hR hB hL (ht k)) hku
  refine tensor_count_from_columns_bound F G T L R M qF qG hR hM hL hG hT (hcnt.trans ?_)
  apply detectCount_mono
  intro g hg hn
  exact coordinate_detection L T a t hcoord ha k g hn

#print axioms tensor_count_from_columns_bound
#print axioms arithmetic_robust_tensor_bound
end Nightfall.GLN.Robust
