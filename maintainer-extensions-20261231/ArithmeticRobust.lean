import RankFactor

open scoped BigOperators
open Finset
namespace Nightfall.GLN.Robust
variable {ι κ τ K : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [Field K] [CharZero K]

/-- A detecting column test forces at least qF tagged detections. -/
theorem tensor_count_from_columns (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (T : ι → K)
    (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (hT : RobustHull (m^3) qF F T)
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
    have hb : Bounded (m^3) l := by
      intro i
      have hh := intEval_bound (L i) g m m (by linarith) (by linarith) (hL i) (hG g hg')
      change |(intEval (L i) g : ℝ)| ≤ m^3
      exact hh.trans (by calc
        (Fintype.card κ : ℝ)*(m*m) ≤ m*(m*m) := by gcongr
        _ = m^3 := by ring)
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

/-- Contract a bounded integer coordinate of the arithmetic target into an
actual integer test on the second factor. -/
def coordinateTest (L : ι → κ → ℤ) (t : ι → ℤ) : κ → ℤ := fun j => ∑ i, L i j*t i

theorem coordinateTest_bound (L : ι → κ → ℤ) (t : ι → ℤ) (m B : ℝ)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (ht : Bounded B t) :
    Bounded (Fintype.card ι * (m*B)) (coordinateTest L t) := by
  intro j
  exact intEval_bound (fun i => L i j) t m B hm hB (fun i => hL i j) ht

theorem coordinate_tensor_expansion (L : ι → κ → ℤ) (T : ι → K) (U : κ → K)
    (a : τ → K) (t : τ → ι → ℤ)
    (hT : ∀ i, T i = ∑ k, a k * (t k i : K)) :
    tensorPair L T U = ∑ k, a k * pair (coordinateTest L (t k)) U := by
  classical
  unfold tensorPair pair coordinateTest
  calc
    _ = ∑ i, ∑ j, ∑ k, a k*((L i j : K)*(t k i : K))*U j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hT, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ i, ∑ k, ∑ j, a k*((L i j : K)*(t k i : K))*U j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, a k*((L i j : K)*(t k i : K))*U j := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, a k*((L i j : K)*(t k i : K))*U j := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => by ring)

/-- A nonzero integer coordinate cannot be cancelled by other rationally
independent field directions in a pairing against an integer dictionary. -/
theorem coordinate_detection (L : ι → κ → ℤ) (T : ι → K) (a : τ → K) (t : τ → ι → ℤ)
    (hT : ∀ i, T i = ∑ k, a k * (t k i : K)) (ha : LinearIndependent ℚ a)
    (k : τ) (g : κ → ℤ) (hneq : pair (coordinateTest L (t k)) (fun j => (g j : K)) ≠ 0) :
    tensorPair L T (fun j => (g j : K)) ≠ 0 := by
  intro hz
  rw [coordinate_tensor_expansion L T (fun j => (g j : K)) a t hT] at hz
  let c : τ → ℚ := fun k => (intEval (coordinateTest L (t k)) g : ℚ)
  have hlin : ∑ k, c k • a k = 0 := by
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Rat.smul_def]
    change ((intEval (coordinateTest L (t i)) g : ℚ) : K) * a i = _
    rw [Rat.cast_intCast, intEval_cast, mul_comm]
  have hzero := (Fintype.linearIndependent_iff.mp ha) c hlin k
  change (intEval (coordinateTest L (t k)) g : ℚ) = 0 at hzero
  have hc : intEval (coordinateTest L (t k)) g = 0 := by exact_mod_cast hzero
  exact hneq (by rw [← intEval_cast, hc]; simp)

/-- Strong arithmetic application: no rank restriction on output tests, no count
restriction on input dictionaries or field-coordinate count. A target with bounded
integer coordinates in a rationally independent family yields multiplicative
robustness at cubic rather than seventh-power test height. -/
theorem arithmetic_robust_tensor (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (T : ι → K) (U : κ → K)
    (L : ι → κ → ℤ) (m B : ℝ) (qF qG : ℕ) (a : τ → K) (t : τ → ι → ℤ)
    (hm : 2 ≤ m) (hB : 0 ≤ B) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (ht : ∀ k, Bounded B (t k)) (hcoord : ∀ i, T i = ∑ k, a k * (t k i : K))
    (ha : LinearIndependent ℚ a)
    (hT : RobustHull (m^3) qF F T)
    (hU : RobustHull (Fintype.card ι * (m*B)) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF * qG ≤ tensorDetectCount F G L := by
  classical
  rw [coordinate_tensor_expansion L T U a t hcoord] at hneq
  obtain ⟨k,hk,hkn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneq
  have hku : pair (coordinateTest L (t k)) U ≠ 0 := by
    intro hz
    exact hkn (by rw [hz,mul_zero])
  have hcnt := hU (coordinateTest L (t k)) (coordinateTest_bound L (t k) m B (by linarith) hB hL (ht k)) hku
  refine tensor_count_from_columns F G T L m qF qG hm hJ hL hG hT (hcnt.trans ?_)
  apply detectCount_mono
  intro g hg hn
  exact coordinate_detection L T a t hcoord ha k g hn

#print axioms tensor_count_from_columns
#print axioms coordinate_detection
#print axioms arithmetic_robust_tensor
end Nightfall.GLN.Robust
