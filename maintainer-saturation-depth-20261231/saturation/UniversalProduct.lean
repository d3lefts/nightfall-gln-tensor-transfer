import LogRobust
import VariableHeight

open scoped BigOperators
open Finset

namespace Nightfall.GLN.Robust
variable {ι κ α K : Type*} [Fintype ι] [Fintype κ] [Field K] [CharZero K]

/-- Eliminate a bad offer by integer row operations; the effective cutoff
depends on the number of generating rows, not dictionary cardinality. -/
noncomputable def eliminationCutoff (m : ℝ) : ℕ → ℝ → ℝ
  | 0, B => B
  | n+1, B => eliminationCutoff m n (2*m^2*B^2)

theorem eliminationCutoff_ge (m B : ℝ) (n : ℕ) (hm : 2 ≤ m) (hB : 1 ≤ B) :
    B ≤ eliminationCutoff m n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    have h : B ≤ 2*m^2*B^2 := by
      calc
        B ≤ B*B := by nlinarith
        _ ≤ 2*m^2*B^2 := by nlinarith [sq_nonneg (m-2)]
    exact h.trans (ih _ (hB.trans h))

/-- A finite field-linear combination of bounded integer row tests can always
be replaced by one bounded integer test detecting the target and killing
every dictionary offer killed by the original combination. -/
theorem integer_detection_elimination
    (m : ℝ) (n : ℕ) (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (G : Finset (κ → ℤ)) (U : κ → K) (hG : ∀ g ∈ G, Bounded m g)
    (B : ℝ) (s : Finset α) (r : α → κ → ℤ) (a : α → K)
    (hB : 1 ≤ B) (hs : s.card ≤ n+1) (hr : ∀ i ∈ s, Bounded B (r i))
    (hneq : (∑ i ∈ s, a i * pair (r i) U) ≠ 0) :
    ∃ w : κ → ℤ, Bounded (eliminationCutoff m n B) w ∧ pair w U ≠ 0 ∧
      ∀ g ∈ G, (∑ i ∈ s, a i * pair (r i) (fun j => (g j : K))) = 0 →
        pair w (fun j => (g j : K)) = 0 := by
  classical
  induction n generalizing B s r a with
  | zero =>
    obtain ⟨p,hp,hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneq
    have hcard : s.card = 1 := by
      have := card_pos.mpr ⟨p,hp⟩
      omega
    obtain ⟨x,hx⟩ := card_eq_one.mp hcard
    have hpx : p = x := by simpa [hx] using hp
    subst x
    refine ⟨r p,hr p hp,?_,?_⟩
    · intro h; exact hpne (by rw [h,mul_zero])
    · intro g hg hz
      have ha : a p ≠ 0 := by intro h; exact hpne (by rw [h,zero_mul])
      have hh : a p * pair (r p) (fun j => (g j : K)) = 0 := by simpa [hx] using hz
      exact (mul_eq_zero.mp hh).resolve_left ha
  | succ n ih =>
    by_cases hex : ∃ g ∈ G, (∑ i ∈ s, a i * pair (r i) (fun j => (g j : K))) = 0 ∧
      ∃ p ∈ s, pair (r p) (fun j => (g j : K)) ≠ 0
    · obtain ⟨g,hg,hzero,p,hp,hpne⟩ := hex
      let w : α → κ → ℤ := fun i j => intEval (r p) g * r i j - intEval (r i) g * r p j
      let C := 2*m^2*B^2
      have hc : 1 ≤ C := by
        dsimp [C]
        calc
          (1:ℝ) ≤ B := hB
          _ ≤ B*B := by nlinarith
          _ ≤ 2*m^2*B^2 := by nlinarith [sq_nonneg (m-2)]
      have hw (i : α) (hi : i ∈ s.erase p) : Bounded C (w i) := by
        intro j
        refine (difference_bound (r p) (r i) g B m (by linarith) (by linarith)
          (hr p hp) (hr i (mem_erase.mp hi).2) (hG g hg) j).trans ?_
        dsimp [C]
        calc
          2 * (Fintype.card κ : ℝ) * B^2 * m ≤ 2 * m * B^2 * m := by gcongr
          _ = _ := by ring
      have hsize : (s.erase p).card ≤ n+1 := by
        rw [card_erase_of_mem hp]; omega
      have hcomb (X : κ → K) :
          ∑ i ∈ s.erase p, a i * pair (w i) X =
            pair (r p) (fun j => (g j : K)) * (∑ i ∈ s, a i * pair (r i) X) := by
        have hpzero : pair (w p) X = 0 := by
          simp [w,pair]
        have hsum := sum_erase_add s (fun i => a i * pair (w i) X) hp
        rw [hpzero,mul_zero,add_zero] at hsum
        rw [hsum]
        simp only [w,pair_scaled_difference,mul_sub,Finset.sum_sub_distrib]
        have h1 : ∑ i ∈ s, a i * (pair (r p) (fun j => (g j : K)) * pair (r i) X) =
          pair (r p) (fun j => (g j : K)) * (∑ i ∈ s, a i * pair (r i) X) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        have h2 : ∑ i ∈ s, a i * (pair (r i) (fun j => (g j : K)) * pair (r p) X) =
          (∑ i ∈ s, a i * pair (r i) (fun j => (g j : K))) * pair (r p) X := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        rw [h1,h2,hzero,zero_mul,sub_zero]
      obtain ⟨v,hv,hvne,hvbad⟩ := ih C (s.erase p) w a hc hsize hw
        (by rw [hcomb]; exact mul_ne_zero hpne hneq)
      refine ⟨v,?_,hvne,?_⟩
      · exact hv
      · intro f hf hfzero
        apply hvbad f hf
        rw [hcomb,hfzero,mul_zero]
    · obtain ⟨p,hp,hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneq
      refine ⟨r p,fun j => (hr p hp j).trans (eliminationCutoff_ge m B (n+1) hm hB),?_,?_⟩
      · intro h; exact hpne (by rw [h,mul_zero])
      · intro g hg hz
        by_contra h
        exact hex ⟨g,hg,hz,p,hp,h⟩

/-- All characteristic-zero fields and arbitrary targets: multiplicative
robustness at the rank-adaptive elimination cutoff. -/
theorem universal_product_rank_bound (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (m : ℝ) (qF qG n : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (s : Finset α) (r : α → κ → ℤ) (a : α → K) (hs : s.card ≤ n+1)
    (hr : ∀ i ∈ s, Bounded m (r i))
    (hrep : ∀ X : κ → K, tensorPair L T X = ∑ i ∈ s, a i * pair (r i) X)
    (hT : RobustHull (m^3) qF F T) (hU : RobustHull (eliminationCutoff m n m) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF*qG ≤ tensorDetectCount F G L := by
  classical
  obtain ⟨w,hw,hwne,hwbad⟩ := integer_detection_elimination m n hm hJ G U hG m s r a
    (by linarith) hs hr (by rw [← hrep]; exact hneq)
  have hcnt := hU w hw hwne
  refine tensor_count_from_columns F G T L m qF qG hm hJ hL hG hT (hcnt.trans ?_)
  apply detectCount_mono
  intro g hg hgn
  intro hz
  exact hgn (hwbad g hg (by rw [← hrep]; exact hz))

theorem universal_product_dimension_bound (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (hT : RobustHull (m^3) qF F T)
    (hU : RobustHull (eliminationCutoff m (Fintype.card ι - 1) m) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF*qG ≤ tensorDetectCount F G L := by
  classical
  refine universal_product_rank_bound F G T U L m qF qG (Fintype.card ι - 1) hm hJ hL hG
    univ L T (by simp; omega) (fun i _ j => hL i j) ?_ hT hU hneq
  intro X
  unfold tensorPair pair
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Intrinsic row-rank refinement. No bounded-coordinate assumption on
either target or bound on the dictionary's cardinality. -/
theorem universal_product_intrinsic_rank (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (m : ℝ) (qF qG n : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (hRank : Module.finrank K (Submodule.span K (Set.range fun i : ι => fun j : κ => (L i j : K))) ≤ n+1)
    (hT : RobustHull (m^3) qF F T)
    (hU : RobustHull (eliminationCutoff m n m) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF*qG ≤ tensorDetectCount F G L := by
  classical
  let row : ι → (κ → K) := fun i j => (L i j : K)
  obtain ⟨A,hA,hcard,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (Set.range row)
  have ha (x : A) : ∃ i : ι, row i = (x : κ → K) := hA x.property
  choose i hi using ha
  let r : A → κ → ℤ := fun x => L (i x)
  let V : κ → K := ∑ i : ι, T i • row i
  have hV : V ∈ Submodule.span K (A : Set (κ → K)) := by
    rw [hspan]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  have hset : Set.range (fun x : A => (x : κ → K)) = (A : Set (κ → K)) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact y.property
    · intro h; exact ⟨⟨x,h⟩,rfl⟩
  rw [←hset, Submodule.mem_span_range_iff_exists_fun] at hV
  obtain ⟨c,hc⟩ := hV
  refine universal_product_rank_bound F G T U L m qF qG n hm hJ hL hG
    (univ : Finset A) r c ?_ (fun x _ j => hL (i x) j) ?_ hT hU hneq
  · simpa using hcard.le.trans hRank
  · intro X
    have heq (j : κ) : (∑ i : ι, T i * (L i j : K)) =
        ∑ x : A, c x * (r x j : K) := by
      have h := congrFun hc j
      simp only [V,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      exact (congrFun (hi x) j).symm
    unfold tensorPair pair
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (univ : Finset A))]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [mul_comm (L _ _ : K) (T _)]
    rw [← Finset.sum_mul, ←Finset.sum_mul, heq]

#print axioms Nightfall.GLN.Robust.eliminationCutoff_ge
#print axioms Nightfall.GLN.Robust.integer_detection_elimination
#print axioms Nightfall.GLN.Robust.universal_product_rank_bound
#print axioms Nightfall.GLN.Robust.universal_product_dimension_bound
#print axioms Nightfall.GLN.Robust.universal_product_intrinsic_rank

end Nightfall.GLN.Robust
