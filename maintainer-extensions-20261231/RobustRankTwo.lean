import Transfer7

open scoped BigOperators
open Finset
namespace Nightfall.GLN.Robust
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K] [CharZero K]

noncomputable def detectCount (F : Finset (ι → ℤ)) (v : (ι → ℤ) → K) : ℕ := by
  classical exact (F.filter (fun f => v f ≠ 0)).card

def Bounded (H : ℝ) (r : ι → ℤ) : Prop := ∀ i, |(r i : ℝ)| ≤ H

def intEval (r f : ι → ℤ) : ℤ := ∑ i, r i * f i

def RobustHull (H : ℝ) (q : ℕ) (F : Finset (ι → ℤ)) (T : ι → K) : Prop :=
  ∀ L : ι → ℤ, Bounded H L → pair L T ≠ 0 →
    q ≤ detectCount F (fun f => pair L (fun i => (f i : K)))

theorem detectCount_mono (F : Finset (ι → ℤ)) (v w : (ι → ℤ) → K)
    (h : ∀ f ∈ F, v f ≠ 0 → w f ≠ 0) : detectCount F v ≤ detectCount F w := by
  classical
  unfold detectCount
  exact card_le_card (fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1, h f (mem_filter.mp hf).1 (mem_filter.mp hf).2⟩)

theorem robust_one_iff (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → K) :
    RobustHull H 1 F T ↔ Fourier.Hull H F T := by
  classical
  constructor
  · intro h L hL hAnn
    by_contra hn
    have hc := h L hL hn
    change 1 ≤ (F.filter (fun f => pair L (fun i => (f i : K)) ≠ 0)).card at hc
    have hpos : 0 < (F.filter (fun f => pair L (fun i => (f i : K)) ≠ 0)).card := by omega
    obtain ⟨f,hf⟩ := card_pos.mp hpos
    exact (mem_filter.mp hf).2 (by simpa [pair] using (show ((∑ i, L i*f i : ℤ):K)=0 from by rw [hAnn f (mem_filter.mp hf).1]; simp))
  · intro h L hL hn
    change 1 ≤ (F.filter (fun f => pair L (fun i => (f i : K)) ≠ 0)).card
    by_contra! hnot
    have hz : (F.filter fun f => pair L (fun i => (f i : K)) ≠ 0) = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp hnot)
    apply hn
    apply h L hL
    intro f hf
    by_contra hne
    have hc : pair L (fun i => (f i : K)) ≠ 0 := by
      simpa [pair] using (show ((∑ i, L i*f i : ℤ):K) ≠ 0 from by exact_mod_cast hne)
    have hm : f ∈ F.filter (fun f => pair L (fun i => (f i : K)) ≠ 0) := mem_filter.mpr ⟨hf,hc⟩
    rw [hz] at hm
    exact notMem_empty f hm

theorem intEval_cast (r f : ι → ℤ) : (intEval r f : K) = pair r (fun i => (f i : K)) := by
  simp [intEval,pair]

theorem intEval_bound (r f : ι → ℤ) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hr : Bounded B r) (hf : Bounded M f) : |(intEval r f : ℝ)| ≤ Fintype.card ι * (B*M) := by
  unfold intEval
  push_cast
  exact finite_sum_abs_le _ _ fun i => by rw [abs_mul]; exact mul_le_mul (hr i) (hf i) (abs_nonneg _) hB

theorem pair_scaled_difference (r s g : ι → ℤ) (x : ι → K) :
    pair (fun i => intEval r g * s i - intEval s g * r i) x =
      pair r (fun i => (g i : K)) * pair s x - pair s (fun i => (g i : K)) * pair r x := by
  rw [← intEval_cast, ← intEval_cast]
  unfold pair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

/-- The elimination certificate is an actual bounded integer GLN test. -/
theorem difference_bound (r s g : ι → ℤ) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hr : Bounded B r) (hs : Bounded B s) (hg : Bounded M g) :
    Bounded (2 * Fintype.card ι * B^2 * M) (fun i => intEval r g * s i - intEval s g * r i) := by
  intro i
  push_cast
  calc
    |(intEval r g : ℝ) * (s i : ℝ) - (intEval s g : ℝ) * (r i : ℝ)| ≤
        |(intEval r g : ℝ) * (s i : ℝ)| + |(intEval s g : ℝ) * (r i : ℝ)| := abs_sub _ _
    _ ≤ (Fintype.card ι * (B*M))*B + (Fintype.card ι * (B*M))*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (intEval_bound r g B M hB hM hr hg) (hs i) (abs_nonneg _) (by positivity))
        (mul_le_mul (intEval_bound s g B M hB hM hs hg) (hr i) (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Robust integer-test recovery extends to every functional in the span of two
bounded integer tests, with a controlled elimination height. -/
theorem rank_two_detection (F : Finset (ι → ℤ)) (T : ι → K) (H B M : ℝ) (q : ℕ)
    (r s : ι → ℤ) (a b : K)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hBH : B ≤ H) (hH : 2 * Fintype.card ι * B^2 * M ≤ H)
    (hr : Bounded B r) (hs : Bounded B s) (hF : ∀ f ∈ F, Bounded M f)
    (hT : RobustHull H q F T) (hneq : a * pair r T + b * pair s T ≠ 0) :
    q ≤ detectCount F (fun f => a * pair r (fun i => (f i : K)) + b * pair s (fun i => (f i : K))) := by
  classical
  let ev : (ι → ℤ) → K := fun f => a * pair r (fun i => (f i : K)) + b * pair s (fun i => (f i : K))
  change q ≤ detectCount F ev
  by_cases hex : ∃ f ∈ F, ev f = 0 ∧ (pair r (fun i => (f i : K)) ≠ 0 ∨ pair s (fun i => (f i : K)) ≠ 0)
  · obtain ⟨g,hg,hz,hgn⟩ := hex
    let w : ι → ℤ := fun i => intEval r g * s i - intEval s g * r i
    have hw : Bounded H w := fun i => (difference_bound r s g B M hB hM hr hs (hF g hg) i).trans hH
    have hwEq (x : ι → K) := pair_scaled_difference (K:=K) r s g x
    change a * pair r (fun i => (g i : K)) + b * pair s (fun i => (g i : K)) = 0 at hz
    rcases hgn with hgr | hgs
    · have hid (x : ι → K) : (a * pair r x + b * pair s x) * pair r (fun i => (g i : K)) = b * pair w x := by
        rw [show pair w x = _ from hwEq x]
        linear_combination pair r x * hz
      have hwT : pair w T ≠ 0 := by
        intro hwz
        have he := hid T
        rw [hwz,mul_zero] at he
        exact (mul_ne_zero hneq hgr) he
      refine (hT w hw hwT).trans (detectCount_mono F _ ev ?_)
      intro f hf hn hz'
      have he := hid (fun i => (f i : K))
      change (a * pair r _ + b * pair s _) = 0 at hz'
      rw [hz',zero_mul] at he
      have hb : b ≠ 0 := by
        intro hb0
        rw [hb0,zero_mul] at hz
        have ha := (mul_eq_zero.mp (by simpa using hz : a * pair r (fun i => (g i : K)) = 0)).resolve_right hgr
        exact hneq (by simp [ha,hb0])
      exact (mul_ne_zero hb hn) he.symm
    · have hid (x : ι → K) : (a * pair r x + b * pair s x) * pair s (fun i => (g i : K)) = -a * pair w x := by
        rw [show pair w x = _ from hwEq x]
        linear_combination pair s x * hz
      have hwT : pair w T ≠ 0 := by
        intro hwz
        have he := hid T
        rw [hwz,mul_zero] at he
        exact (mul_ne_zero hneq hgs) he
      refine (hT w hw hwT).trans (detectCount_mono F _ ev ?_)
      intro f hf hn hz'
      have he := hid (fun i => (f i : K))
      change (a * pair r _ + b * pair s _) = 0 at hz'
      rw [hz',zero_mul] at he
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0,zero_mul,zero_add] at hz
        have hb := (mul_eq_zero.mp hz).resolve_right hgs
        exact hneq (by simp [ha0,hb])
      exact (mul_ne_zero (neg_ne_zero.mpr ha) hn) he.symm
  · have hzero : ∀ f ∈ F, ev f = 0 → pair r (fun i => (f i : K)) = 0 ∧ pair s (fun i => (f i : K)) = 0 := by
      intro f hf he
      exact ⟨not_not.mp (fun hn => hex ⟨f,hf,he,Or.inl hn⟩),not_not.mp (fun hn => hex ⟨f,hf,he,Or.inr hn⟩)⟩
    by_cases hrT : pair r T = 0
    · have hsT : pair s T ≠ 0 := by
        intro hs0
        exact hneq (by simp [hrT,hs0])
      exact (hT s (fun i => (hs i).trans hBH) hsT).trans (detectCount_mono F _ ev fun f hf hn hz => hn (hzero f hf hz).2)
    · exact (hT r (fun i => (hr i).trans hBH) hrT).trans (detectCount_mono F _ ev fun f hf hn hz => hn (hzero f hf hz).1)

/-- Flattened rank-two GLN test, expressed using two bounded integer rows.
All rank-at-most-two integer matrices admit such a representation with actual rows. -/
theorem rank_two_pair_factorization (L : ι → κ → ℤ) (T : ι → K) (U : κ → K)
    (r s : κ → ℤ) (a b : ι → K)
    (hL : ∀ i j, (L i j : K) = a i * (r j : K) + b i * (s j : K)) :
    tensorPair L T U = (∑ i, a i*T i)*pair r U + (∑ i, b i*T i)*pair s U := by
  classical
  unfold tensorPair pair
  calc
    _ = ∑ i, (a i*T i*(∑ j, (r j : K)*U j) + b i*T i*(∑ j, (s j : K)*U j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hL]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]

/-- Cardinality of detected tagged tensor pairs. The product is indexed, not
silently deduplicated as a Finset of matrices. -/
noncomputable def tensorDetectCount (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (L : ι → κ → ℤ) : ℕ := by
  classical exact ((F ×ˢ G).filter fun p => tensorPair (K:=ℚ) L (fun i => (p.1 i : ℚ)) (fun j => (p.2 j : ℚ)) ≠ 0).card

/-- For a rank-two output witness, robustness multiplies at the much reduced
contraction/elimination heights, with no dictionary-cardinality hypothesis. -/
theorem rank_two_robust_tensor (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (T : ι → K) (U : κ → K)
    (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ) (r s : κ → ℤ) (a b : ι → K)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hr : Bounded m r) (hs : Bounded m s) (hG : ∀ g ∈ G, Bounded m g)
    (hfactor : ∀ i j, (L i j : K) = a i * (r j : K) + b i * (s j : K))
    (hT : RobustHull (m^3) qF F T) (hU : RobustHull (2*m^4) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF * qG ≤ tensorDetectCount F G L := by
  classical
  let v (g : κ → ℤ) : K := tensorPair L T (fun j => (g j : K))
  have hfactorT := rank_two_pair_factorization L T U r s a b hfactor
  have hcnt : qG ≤ detectCount G v := by
    have h := rank_two_detection G U (2*m^4) m m qG r s (∑ i, a i*T i) (∑ i, b i*T i)
      (by linarith) (by linarith) (by have hp : m ≤ m^4 := le_self_pow₀ (by linarith) (by decide); linarith)
      (by calc
        2 * (Fintype.card κ : ℝ) * m^2 * m ≤ 2*m*m^2*m := by gcongr
        _ = 2*m^4 := by ring)
      hr hs hG hU (by rwa [← hfactorT])
    convert h using 1
    congr 1
    funext g
    exact rank_two_pair_factorization L T (fun j => (g j : K)) r s a b hfactor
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

#print axioms robust_one_iff
#print axioms rank_two_detection
#print axioms rank_two_robust_tensor
end Nightfall.GLN.Robust
