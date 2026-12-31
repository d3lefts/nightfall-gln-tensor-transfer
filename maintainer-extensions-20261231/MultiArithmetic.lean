import ExactBudgetDP
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Robust
variable {ι J τ K : Type*} [Fintype ι] [Fintype J] [Fintype τ] [Field K] [CharZero K]

/-- Tagged dictionary recovery, allowing coincident materialized offers. -/
noncomputable def tagCount (f : J → K) : ℕ := by classical exact (univ.filter fun j => f j ≠ 0).card

def TagRobust (H : ℝ) (q : ℕ) (F : J → ι → ℤ) (T : ι → K) : Prop :=
  ∀ L : ι → ℤ, Bounded H L → pair L T ≠ 0 → q ≤ tagCount (fun j => pair L (fun i => (F j i : K)))

def multiEval {n : ℕ} (L : (Fin n → ι) → ℤ) (T : Fin n → ι → K) : K :=
  ∑ p, (L p : K)*∏ j,T j (p j)

theorem multiEval_cons {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (T : Fin (n+1) → ι → K) :
    multiEval L T = ∑ i, T 0 i * multiEval (fun p => L (Fin.cons i p)) (fun j => T j.succ) := by
  classical
  unfold multiEval
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp (fun p => (L p : K)*∏ j,T j (p j)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ]
  ring

def headCoordinate {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (t : ι → ℤ) : (Fin n → ι) → ℤ :=
  fun p => ∑ i, L (Fin.cons i p)*t i

def headTest {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (S : Fin n → ι → ℤ) : ι → ℤ :=
  fun i => ∑ p : Fin n → ι, L (Fin.cons i p)*∏ j,S j (p j)

theorem multiEval_coordinate {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (T : Fin (n+1) → ι → K)
    (a : τ → K) (t : τ → ι → ℤ) (hcoord : ∀ i, T 0 i = ∑ k,a k*(t k i : K)) :
    multiEval L T = ∑ k, a k*multiEval (headCoordinate L (t k)) (fun j => T j.succ) := by
  classical
  rw [multiEval_cons]
  simp_rw [hcoord,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold multiEval headCoordinate
  push_cast
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem headEvaluation {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (T : ι → K) (S : Fin n → ι → ℤ) :
    multiEval L (Fin.cons T (fun j i => (S j i : K))) = pair (headTest L S) T := by
  classical
  rw [multiEval_cons]
  unfold pair headTest multiEval
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem coordinateTest_eval_eq {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (t : ι → ℤ) (S : Fin n → ι → ℤ) :
    multiEval (headCoordinate L t) (fun j i => (S j i : K)) = pair (headTest L S) (fun i => (t i : K)) := by
  classical
  unfold pair headTest multiEval headCoordinate
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem headCoordinate_bound {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (t : ι → ℤ) (R m : ℝ)
    (hR : 0 ≤ R) (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (hL : ∀ p, |(L p : ℝ)| ≤ R) (ht : Bounded m t) : ∀ p, |(headCoordinate L t p : ℝ)| ≤ R*m^2 := by
  intro p
  have hb := intEval_bound (fun i => L (Fin.cons i p)) t R m hR hm (fun i => hL _) ht
  exact hb.trans (by calc
    (Fintype.card ι : ℝ)*(R*m) ≤ m*(R*m) := by gcongr
    _ = R*m^2 := by ring)

theorem headTest_bound {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (S : Fin n → ι → ℤ) (R m : ℝ)
    (hR : 0 ≤ R) (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (hL : ∀ p, |(L p : ℝ)| ≤ R) (hS : ∀ j, Bounded m (S j)) :
    Bounded (R*m^(2*n)) (headTest L S) := by
  classical
  intro i
  unfold headTest
  push_cast
  have hb : ∀ p : Fin n → ι, |(L (Fin.cons i p) : ℝ) * ∏ j, (S j (p j) : ℝ)| ≤ R*m^n := by
    intro p
    rw [abs_mul,Finset.abs_prod]
    refine mul_le_mul (hL _) ?_ (by positivity) hR
    calc
      _ ≤ ∏ _j : Fin n, m := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hS j (p j))
      _ = _ := by simp
  calc
    _ ≤ (Fintype.card (Fin n → ι) : ℝ)*(R*m^n) := finite_sum_abs_le _ _ hb
    _ = ((Fintype.card ι : ℝ)^n)*(R*m^n) := by simp [Fintype.card_fun]
    _ ≤ m^n*(R*m^n) := by gcongr
    _ = _ := by rw [pow_mul]; ring

/-- For a tuple of surviving offers, nonzero selected coordinate forces detection
of the actual first target because the field directions are rationally independent. -/
theorem head_detects_of_coordinate {n : ℕ} (L : (Fin (n+1) → ι) → ℤ) (T : ι → K)
    (S : Fin n → ι → ℤ) (a : τ → K) (t : τ → ι → ℤ) (hcoord : ∀ i,T i = ∑ k,a k*(t k i : K))
    (ha : LinearIndependent ℚ a) (k : τ)
    (hneq : multiEval (headCoordinate L (t k)) (fun j i => (S j i : K)) ≠ 0) : pair (headTest L S) T ≠ 0 := by
  intro hz
  rw [← headEvaluation] at hz
  have h := multiEval_coordinate L (Fin.cons T (fun j i => (S j i : K))) a t (by simpa using hcoord)
  simp only [Fin.cons_succ] at h
  rw [h] at hz
  let c : τ → ℚ := fun k => (intEval (headTest L S) (t k) : ℚ)
  have hlin : ∑ k, c k • a k = 0 := by
    convert hz using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Rat.smul_def]
    change (((intEval (headTest L S) (t j) : ℤ) : ℚ) : K)*a j = _
    rw [Rat.cast_intCast,intEval_cast,coordinateTest_eval_eq,mul_comm]
  have hc := (Fintype.linearIndependent_iff.mp ha) c hlin k
  change (intEval (headTest L S) (t k) : ℚ) = 0 at hc
  have hc0 : intEval (headTest L S) (t k) = 0 := by exact_mod_cast hc
  exact hneq (by rw [coordinateTest_eval_eq,← intEval_cast,hc0]; simp)

/-- Factor the number of tagged detections into a sum of head-fiber counts. -/
theorem tagCount_cons {n : ℕ} (v : (Fin (n+1) → J) → K) :
    tagCount v = ∑ p : Fin n → J, tagCount (fun j => v (Fin.cons j p)) := by
  classical
  unfold tagCount
  simp_rw [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp (fun p => if v p ≠ 0 then 1 else 0), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem tagCount_from_good_tails {n : ℕ} (v : (Fin (n+1) → J) → K) (w : (Fin n → J) → K)
    (q r : ℕ) (hTail : r ≤ tagCount w)
    (hHead : ∀ p, w p ≠ 0 → q ≤ tagCount (fun j => v (Fin.cons j p))) : q*r ≤ tagCount v := by
  classical
  let good := (univ : Finset (Fin n → J)).filter fun p => w p ≠ 0
  have hr : r ≤ good.card := hTail
  rw [tagCount_cons]
  calc
    q*r ≤ q*good.card := Nat.mul_le_mul_left _ hr
    _ = ∑ _p ∈ good, q := by simp [Finset.sum_const,Nat.mul_comm]
    _ ≤ ∑ p ∈ good, tagCount (fun j => v (Fin.cons j p)) := Finset.sum_le_sum fun p hp => hHead p (mem_filter.mp hp).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem tagCount_mono_local (v w : J → K) (h : ∀ j, v j ≠ 0 → w j ≠ 0) : tagCount v ≤ tagCount w := by
  classical
  unfold tagCount
  exact card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _,h j (mem_filter.mp hj).2⟩)

/-- Multiway finite-height arithmetic tensor robust transfer. n+1 factors, the
first n arithmetically modeled; arbitrary last factor. Tags are retained through
the full product. All ambient spaces and tag spaces can be padded to a common
finite type; no relation between their cardinalities is needed. -/
theorem multi_arithmetic_robust (n : ℕ) (L : (Fin (n+1) → ι) → ℤ)
    (T : Fin (n+1) → ι → K) (F : Fin (n+1) → J → ι → ℤ) (q : Fin (n+1) → ℕ)
    (R m : ℝ) (hR : 0 ≤ R) (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (hL : ∀ p, |(L p : ℝ)| ≤ R) (hF : ∀ j f, Bounded m (F j f))
    (a : Fin n → τ → K) (t : Fin n → τ → ι → ℤ)
    (ha : ∀ j, LinearIndependent ℚ (a j)) (ht : ∀ j k, Bounded m (t j k))
    (hcoord : ∀ (j : Fin n) i, T j.castSucc i = ∑ k, a j k*(t j k i : K))
    (hRob : ∀ j, TagRobust (R*m^(2*n)) (q j) (F j) (T j))
    (hneq : multiEval L T ≠ 0) :
    (∏ j,q j) ≤ tagCount (fun p : Fin (n+1) → J => multiEval L (fun j i => (F j (p j) i : K))) := by
  classical
  induction n generalizing R with
  | zero =>
    let v : (Fin 1 → J) → K := fun p => multiEval L (fun j i => (F j (p j) i : K))
    let w : (Fin 0 → J) → K := fun _ => 1
    have hw : 1 ≤ tagCount w := by simp [tagCount,w,Fintype.card_fun]
    rw [Fin.prod_univ_succ]
    refine tagCount_from_good_tails v w (q 0) 1 hw ?_
    intro p hp
    let S : Fin 0 → ι → ℤ := fun j => F j.succ (p j)
    have hhead : pair (headTest L S) (T 0) ≠ 0 := by
      have eqT : T = Fin.cons (T 0) (fun j i => (S j i : K)) := by
        funext j i
        rw [Fin.eq_zero j,Fin.cons_zero]
      rwa [eqT,headEvaluation] at hneq
    have hh := hRob 0 (headTest L S) (headTest_bound L S R m hR hm hI hL (fun j => Fin.elim0 j)) hhead
    refine hh.trans (tagCount_mono_local _ _ ?_)
    intro f hf
    change multiEval L (fun j i => (F j (Fin.cons (α:=fun _ => J) f p j) i : K)) ≠ 0
    have hEq : (fun j i => (F j (Fin.cons (α:=fun _ => J) f p j) i : K)) = Fin.cons (fun i => (F 0 f i : K)) (fun j i => (S j i : K)) := by
      funext j i
      rw [Fin.eq_zero j,Fin.cons_zero,Fin.cons_zero]
    rwa [hEq,headEvaluation]
  | succ n ih =>
    have hncoord : ∀ i, T 0 i = ∑ k,a 0 k*(t 0 k i : K) := by simpa using hcoord 0
    have hsum := multiEval_coordinate L T (a 0) (t 0) hncoord
    rw [hsum] at hneq
    obtain ⟨k,hk,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneq
    have htail : multiEval (headCoordinate L (t 0 k)) (fun j => T j.succ) ≠ 0 := by
      intro hz
      exact hn (by rw [hz,mul_zero])
    have hHeight : R*m^2*m^(2*n) = R*m^(2*(n+1)) := by
      rw [show 2*(n+1)=2+2*n by omega,pow_add]
      ring
    have hctail : (∏ j : Fin (n+1),q j.succ) ≤ tagCount (fun p : Fin (n+1) → J => multiEval (headCoordinate L (t 0 k)) (fun j i => (F j.succ (p j) i : K))) := by
      apply ih (headCoordinate L (t 0 k)) (fun j => T j.succ) (fun j => F j.succ) (fun j => q j.succ) (R*m^2) (by positivity)
        (headCoordinate_bound L (t 0 k) R m hR hm hI hL (ht 0 k)) (fun j f => hF j.succ f)
        (fun j => a j.succ) (fun j => t j.succ) (fun j => ha j.succ) (fun j k => ht j.succ k)
      · intro j i
        exact hcoord j.succ i
      · intro j
        rw [hHeight]
        exact hRob j.succ
      · exact htail
    rw [Fin.prod_univ_succ]
    refine tagCount_from_good_tails _ _ (q 0) _ hctail ?_
    intro p hp
    let S : Fin (n+1) → ι → ℤ := fun j => F j.succ (p j)
    have hhead := head_detects_of_coordinate L (T 0) S (a 0) (t 0) hncoord (ha 0) k hp
    have hh := hRob 0 (headTest L S) (headTest_bound L S R m hR hm hI hL (fun j => hF _ _)) hhead
    refine hh.trans (tagCount_mono_local _ _ ?_)
    intro f hf
    have hEq : (fun j i => (F j (Fin.cons (α:=fun _ => J) f p j) i : K)) = Fin.cons (fun i => (F 0 f i : K)) (fun j i => (S j i : K)) := by
      funext j i
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [S]
    change multiEval L (fun j i => (F j (Fin.cons (α:=fun _ => J) f p j) i : K)) ≠ 0
    rwa [hEq,headEvaluation]

/-- The common-scale form: with n+1 factors we need only exponent 2n+1,
not successive powers of the binary transfer exponent. -/
theorem multi_arithmetic_robust_linear_cutoff (n : ℕ) (L : (Fin (n+1) → ι) → ℤ)
    (T : Fin (n+1) → ι → K) (F : Fin (n+1) → J → ι → ℤ) (q : Fin (n+1) → ℕ)
    (m : ℝ) (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (hL : ∀ p, |(L p : ℝ)| ≤ m) (hF : ∀ j f, Bounded m (F j f))
    (a : Fin n → τ → K) (t : Fin n → τ → ι → ℤ)
    (ha : ∀ j, LinearIndependent ℚ (a j)) (ht : ∀ j k, Bounded m (t j k))
    (hcoord : ∀ (j : Fin n) i, T j.castSucc i = ∑ k,a j k*(t j k i : K))
    (hRob : ∀ j, TagRobust (m^(2*n+1)) (q j) (F j) (T j))
    (hneq : multiEval L T ≠ 0) :
    (∏ j,q j) ≤ tagCount (fun p : Fin (n+1) → J => multiEval L (fun j i => (F j (p j) i : K))) := by
  apply multi_arithmetic_robust n L T F q m m hm hm hI hL hF a t ha ht hcoord
  · intro j
    rw [pow_succ] at hRob
    simpa only [mul_comm] using hRob j
  · exact hneq

/-- The full tagged tensor product remains a GLN Hull after fewer than the
product of all individual demands have been erased. -/
theorem multi_arithmetic_erasure_linear_cutoff [DecidableEq J] [DecidableEq ι] (n : ℕ)
    (T : Fin (n+1) → ι → K) (F : Fin (n+1) → J → ι → ℤ) (q : Fin (n+1) → ℕ)
    (m : ℝ) (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (hF : ∀ j f, Bounded m (F j f))
    (a : Fin n → τ → K) (t : Fin n → τ → ι → ℤ)
    (ha : ∀ j, LinearIndependent ℚ (a j)) (ht : ∀ j k, Bounded m (t j k))
    (hcoord : ∀ (j : Fin n) i, T j.castSucc i = ∑ k,a j k*(t j k i : K))
    (hRob : ∀ j, TagRobust (m^(2*n+1)) (q j) (F j) (T j))
    (E : Finset (Fin (n+1) → J)) (hE : E.card < ∏ j,q j) :
    Fourier.Hull m ((univ \ E).image (fun (f : Fin (n+1) → J) (p : Fin (n+1) → ι) => ∏ j,F j (f j) (p j)))
      (fun p => ∏ j,T j (p j)) := by
  classical
  intro L hL hAnn
  by_contra hn
  have hneq : multiEval L T ≠ 0 := hn
  have hc := multi_arithmetic_robust_linear_cutoff n L T F q m hm hI hL hF a t ha ht hcoord hRob hneq
  unfold tagCount at hc
  have hsub : (univ.filter fun f : Fin (n+1) → J => multiEval L (fun j i => (F j (f j) i : K)) ≠ 0) ⊆ E := by
    intro f hf
    by_contra hnE
    have hmem : f ∈ (univ \ E) := mem_sdiff.mpr ⟨mem_univ _,hnE⟩
    have hz := hAnn _ (mem_image_of_mem _ hmem)
    exact (mem_filter.mp hf).2 (by simpa [multiEval] using (show ((∑ p : Fin (n+1) → ι, L p * ∏ j,F j (f j) (p j) : ℤ):K)=0 by rw [hz]; simp))
  exact (not_le_of_gt hE) (hc.trans (card_le_card hsub))

#print axioms multiEval_coordinate
#print axioms coordinateTest_eval_eq
#print axioms multi_arithmetic_robust
#print axioms multi_arithmetic_robust_linear_cutoff
#print axioms multi_arithmetic_erasure_linear_cutoff
end Nightfall.GLN.Robust
