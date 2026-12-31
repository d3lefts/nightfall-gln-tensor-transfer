import MinorProjection

open scoped BigOperators Matrix
open Matrix Finset
namespace Nightfall.GLN.Robust
variable {κ β K : Type*} [Fintype κ] [Fintype β] [Field K] [CharZero K]
noncomputable section
set_option maxHeartbeats 300000
variable [DecidableEq κ] [DecidableEq β]

theorem bounded_detector_of_annihilator_minor
    (G : Finset (κ → ℤ)) (m : ℝ) (hm : 1 ≤ m)
    (hG : ∀ g ∈ G, Bounded m g)
    (a U : κ → K) (hne : a ⬝ᵥ U ≠ 0) :
    ∃ w : κ → ℤ, Bounded (minorCutoff m (Fintype.card κ - 1)) w ∧ pair w U ≠ 0 ∧
      ∀ g ∈ G, a ⬝ᵥ (fun j => (g j : K)) = 0 → pair w (fun j => (g j : K)) = 0 := by
  classical
  let bad := G.filter fun g => a ⬝ᵥ (fun j => (g j : K)) = 0
  let v : bad → (κ → ℚ) := fun g j => (g.val j : ℚ)
  obtain ⟨S,hS,hcard,hspan,hli⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range v)
  have hh (b : S) : ∃ i : bad, v i = (b : κ → ℚ) := hS b.property
  choose f hf using hh
  let X : Matrix κ S ℤ := fun j b => (f b).val j
  let Y : Matrix κ S K := X.map Int.cast
  have hX (i : κ) (j : S) : |(X i j : ℝ)| ≤ m := hG _ (mem_filter.mp (f j).property).1 i
  have hInd : LinearIndependent ℚ (fun b : S => fun j : κ => (X j b : ℚ)) := by
    have heq : (fun b : S => fun j : κ => (X j b : ℚ)) = (fun b : S => (b : κ → ℚ)) := by
      funext b j
      exact congrFun (hf b) j
    rw [heq]
    exact hli
  obtain ⟨e,hDet⟩ := integer_row_minor X hInd
  let P : Matrix κ κ ℤ := minorProjection X e
  have hDetK : (Y.submatrix e id).det ≠ 0 := by
    have hd : ((X.submatrix e id).det : K) = (Y.submatrix e id).det :=
      RingHom.map_det (Int.castRingHom K) _
    rw [← hd]
    exact_mod_cast hDet
  have hcard' : Fintype.card S ≤ Fintype.card κ := by
    rw [Fintype.card_coe]
    rw [hcard]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
  have ha : a ᵥ* Y = 0 := by
    ext j
    change (a ⬝ᵥ (fun i => ((f j).val i : K))) = 0
    exact (mem_filter.mp (f j).property).2
  have hP : P.map (Int.cast : ℤ → K) = minorProjection Y e := minorProjection_cast X e
  have hnu : (P.map (Int.cast : ℤ → K)) *ᵥ U ≠ 0 := by
    intro h0
    have h := minorProjection_vecMul Y e a ha
    rw [hP] at h0
    have hz : a ⬝ᵥ (minorProjection Y e *ᵥ U) = 0 := by rw [h0,dotProduct_zero]
    rw [Matrix.dotProduct_mulVec,h,dotProduct_comm,dotProduct_smul,dotProduct_comm U a] at hz
    -- Scalar in the first dot-product argument.
    exact (mul_ne_zero hDetK hne) (by simpa [smul_eq_mul] using hz)
  obtain ⟨i,hi⟩ : ∃ i : κ, (P.map (Int.cast : ℤ → K) *ᵥ U) i ≠ 0 := by
    by_contra! h
    exact hnu (funext h)
  have hnp : ¬ Function.Surjective e := by
    intro hsurj
    obtain ⟨b,hb⟩ := hsurj i
    rw [←hb] at hi
    apply hi
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_eq_zero
    intro j hj
    change (P (e b) j : K) * U j = 0
    rw [show P (e b) j = 0 from minorProjection_zero_pivot X e b j]
    simp
  have hsmall : Fintype.card S ≤ Fintype.card κ - 1 := by
    have h := Fintype.card_lt_of_injective_not_surjective e e.injective hnp
    omega
  refine ⟨P i,fun j => (minorProjection_bound X e m (by linarith) hX i j).trans (minorCutoff_mono m (by linarith) hsmall),?_,?_⟩
  · exact hi
  · intro g hg hgz
    let gb : bad := ⟨g,mem_filter.mpr ⟨hg,hgz⟩⟩
    have hspan_g : v gb ∈ Submodule.span ℚ (S : Set (κ → ℚ)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self gb)
    have hSet : Set.range (fun b : S => (b : κ → ℚ)) = (S : Set (κ → ℚ)) := by
      ext x
      constructor
      · rintro ⟨b,rfl⟩; exact b.property
      · intro hx; exact ⟨⟨x,hx⟩,rfl⟩
    rw [← hSet,Submodule.mem_span_range_iff_exists_fun] at hspan_g
    obtain ⟨c,hc⟩ := hspan_g
    have hcoeff (j : κ) : (g j : K) = ∑ b : S, (c b : K)*Y j b := by
      have hh := congrFun hc j
      have hEq : (g j : ℚ) = ∑ b : S, c b * (X j b : ℚ) := by
        rw [← show v gb j = (g j : ℚ) by rfl, ← hh]
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro b hb
        congr 1
        exact (congrFun (hf b) j).symm
      have hk := congrArg (fun x : ℚ => (x : K)) hEq
      simpa only [Rat.cast_intCast,Rat.cast_sum,Rat.cast_mul,Y,Matrix.map_apply] using hk
    have hpx : minorProjection Y e * Y = 0 := minorProjection_mul Y e
    have hgy : (fun j : κ => (g j : K)) = Y *ᵥ (fun b => (c b : K)) := by
      funext j
      rw [hcoeff j]
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro b hb
      ring
    have hg0 : minorProjection Y e *ᵥ (fun j : κ => (g j : K)) = 0 := by
      rw [hgy,Matrix.mulVec_mulVec,hpx,Matrix.zero_mulVec]
    have hh := congrFun hg0 i
    rw [← hP] at hh
    exact hh


theorem robustHull_exact_at_minorCutoff (G : Finset (κ → ℤ)) (m H : ℝ)
    (q : ℕ) (U : κ → K) (hm : 1 ≤ m)
    (hG : ∀ g ∈ G, Bounded m g) (hH : minorCutoff m (Fintype.card κ - 1) ≤ H) :
    RobustHull H q G U ↔ ∀ a : κ → K, a ⬝ᵥ U ≠ 0 →
      q ≤ detectCount G (fun g => a ⬝ᵥ (fun j => (g j : K))) := by
  constructor
  · intro h a ha
    obtain ⟨w,hw,hwu,hwbad⟩ := bounded_detector_of_annihilator_minor G m hm hG a U ha
    refine (h w (fun j => (hw j).trans hH) hwu).trans ?_
    exact detectCount_mono _ _ _ (fun g hg hgw hn => hgw (hwbad g hg hn))
  · intro h w hw hwu
    exact h (fun j => (w j : K)) hwu

variable {ι : Type*} [Fintype ι]

/-- Universal multiplicative tensor recovery at a singly exponential cutoff.
Only the second factor's ambient dimension enters the new cutoff. -/
theorem universal_product_minor (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (hT : RobustHull (m^3) qF F T)
    (hU : RobustHull (minorCutoff m (Fintype.card κ - 1)) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF*qG ≤ tensorDetectCount F G L := by
  classical
  let a : κ → K := fun j => ∑ i : ι, (L i j : K)*T i
  have hrep (V : κ → K) : a ⬝ᵥ V = tensorPair L T V := by
    unfold dotProduct a tensorPair
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  obtain ⟨w,hw,hwne,hwz⟩ := bounded_detector_of_annihilator_minor G m (by linarith) hG a U
    (by rw [hrep]; exact hneq)
  have hn := hU w hw hwne
  refine tensor_count_from_columns F G T L m qF qG hm hJ hL hG hT (hn.trans ?_)
  apply detectCount_mono
  intro g hg hgn hz
  apply hgn
  apply hwz g hg
  rw [hrep]; exact hz

/-- Fully asymmetric cutoffs: no dimension bound on either factor and no
boundedness requirement on the first dictionary or either target. -/
theorem universal_product_minor_asymmetric (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (R M : ℝ) (qF qG : ℕ)
    (hR : 0 ≤ R) (hM : 1 ≤ M)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ R) (hG : ∀ g ∈ G, Bounded M g)
    (hT : RobustHull (Fintype.card κ * (R*M)) qF F T)
    (hU : RobustHull (minorCutoff M (Fintype.card κ - 1)) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF*qG ≤ tensorDetectCount F G L := by
  classical
  let a : κ → K := fun j => ∑ i : ι, (L i j : K)*T i
  have hrep (V : κ → K) : a ⬝ᵥ V = tensorPair L T V := by
    unfold dotProduct a tensorPair
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  obtain ⟨w,hw,hwne,hwz⟩ := bounded_detector_of_annihilator_minor G M hM hG a U
    (by rw [hrep]; exact hneq)
  have hn := hU w hw hwne
  refine tensor_count_from_columns_bound F G T L R M qF qG hR (by linarith) hL hG hT (hn.trans ?_)
  apply detectCount_mono
  intro g hg hgn hz
  apply hgn
  apply hwz g hg
  rw [hrep]; exact hz

end
#print axioms Nightfall.GLN.Robust.bounded_detector_of_annihilator_minor
#print axioms Nightfall.GLN.Robust.robustHull_exact_at_minorCutoff
#print axioms Nightfall.GLN.Robust.universal_product_minor
#print axioms Nightfall.GLN.Robust.universal_product_minor_asymmetric

end Nightfall.GLN.Robust
