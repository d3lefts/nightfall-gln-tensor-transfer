import UniversalProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators Matrix
open Matrix Finset
namespace Nightfall.GLN.Robust
variable {κ β K : Type*} [Fintype κ] [Fintype β] [Field K] [CharZero K]
noncomputable section
variable [DecidableEq κ] [DecidableEq β]

def gramProjection {R : Type*} [CommRing R] (X : Matrix κ β R) : Matrix κ κ R :=
  (Xᵀ * X).det • 1 - X * (Xᵀ * X).adjugate * Xᵀ

theorem gramProjection_mul {R : Type*} [CommRing R] (X : Matrix κ β R) :
    gramProjection X * X = 0 := by
  unfold gramProjection
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc X, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, sub_self]

theorem gramProjection_vecMul {R : Type*} [CommRing R] (X : Matrix κ β R)
    (a : κ → R) (ha : a ᵥ* X = 0) :
    a ᵥ* gramProjection X = (Xᵀ * X).det • a := by
  unfold gramProjection
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ha, Matrix.zero_vecMul,
    Matrix.zero_vecMul, sub_zero]

theorem gramProjection_cast (X : Matrix κ β ℤ) :
    (gramProjection X).map (Int.cast : ℤ → K) =
      gramProjection (X.map (Int.cast : ℤ → K)) := by
  let φ := Int.castRingHom K
  have hA : ((Xᵀ * X).map (Int.cast : ℤ → K)) =
      (X.map (Int.cast : ℤ → K))ᵀ * X.map (Int.cast : ℤ → K) := by
    exact Matrix.map_mul (f := φ)
  have hd : ((Xᵀ * X).det : K) =
      ((X.map (Int.cast : ℤ → K))ᵀ * X.map (Int.cast : ℤ → K)).det := by
    exact (RingHom.map_det φ _).trans (congrArg Matrix.det hA)
  have hadj : ((Xᵀ * X).adjugate).map (Int.cast : ℤ → K) =
      ((X.map (Int.cast : ℤ → K))ᵀ * X.map (Int.cast : ℤ → K)).adjugate := by
    exact (RingHom.map_adjugate φ _).trans (congrArg Matrix.adjugate hA)
  unfold gramProjection
  rw [Matrix.map_sub _ (fun _ _ => Int.cast_sub ..)]
  have hm1 : (X * (Xᵀ * X).adjugate * Xᵀ).map (Int.cast : ℤ → K) =
      (X * (Xᵀ * X).adjugate).map (Int.cast : ℤ → K) * Xᵀ.map (Int.cast : ℤ → K) := Matrix.map_mul (f := φ)
  have hm2 : (X * (Xᵀ * X).adjugate).map (Int.cast : ℤ → K) =
      X.map (Int.cast : ℤ → K) * (Xᵀ * X).adjugate.map (Int.cast : ℤ → K) := Matrix.map_mul (f := φ)
  rw [hm1,hm2,hadj]
  congr 1
  ext i j
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul,Int.cast_mul,hd]
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem gram_det_ne_zero (X : Matrix κ β ℤ)
    (hInd : LinearIndependent ℚ (fun b : β => fun i : κ => (X i b : ℚ))) :
    (Xᵀ * X).det ≠ 0 := by
  let Y : Matrix κ β ℚ := X.map Int.cast
  have hr : Y.rank = Fintype.card β := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hInd).symm
  have hgram : (Yᵀ * Y).rank = Fintype.card β := (Matrix.rank_transpose_mul_self Y).trans hr
  have hu : IsUnit (Yᵀ * Y) := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hgram)
  have hd : (Yᵀ * Y).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  intro hz
  apply hd
  have hcast := RingHom.map_det (Int.castRingHom ℚ) (Xᵀ * X)
  rw [hz] at hcast
  have hmap : ((Xᵀ * X).map (Int.cast : ℤ → ℚ)) = Yᵀ * Y := Matrix.map_mul (f := Int.castRingHom ℚ)
  exact (congrArg Matrix.det hmap).symm.trans (by simpa using hcast.symm)

theorem det_abs_bound (M : Matrix β β ℤ) (D : ℝ)
    (hD : 0 ≤ D) (hM : ∀ i j, |(M i j : ℝ)| ≤ D) :
    |(M.det : ℝ)| ≤ (Fintype.card β).factorial * D^(Fintype.card β) := by
  rw [Matrix.det_apply']
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    ∑ σ : Equiv.Perm β, |↑(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, (M (σ i) i : ℝ)| ≤
        ∑ _σ : Equiv.Perm β, D^(Fintype.card β) := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [abs_mul,Finset.abs_prod]
      have hsign : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [hsign,one_mul]
      calc
        ∏ i : β, |(M (σ i) i : ℝ)| ≤ ∏ _i : β, D := by
          gcongr with i hi
          exact hM _ _
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]

/-- Determinantal projection with a singly exponential, explicit rank bound. -/
def gramCutoff (m : ℝ) (r : ℕ) : ℝ :=
  (1 + (r : ℝ)^2*m^2) * r.factorial * (m^3)^r

theorem gramProjection_bound (X : Matrix κ β ℤ) (m : ℝ) (hm : 2 ≤ m)
    (hκ : (Fintype.card κ : ℝ) ≤ m) (hX : ∀ i j, |(X i j : ℝ)| ≤ m) :
    ∀ i j, |((gramProjection X i j : ℤ) : ℝ)| ≤ gramCutoff m (Fintype.card β) := by
  let A := Xᵀ * X
  let C : ℝ := (Fintype.card β).factorial * (m^3)^(Fintype.card β)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA (i j : β) : |(A i j : ℝ)| ≤ m^3 := by
    unfold A
    rw [Matrix.mul_apply]
    push_cast
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      ∑ k : κ, |(X k i : ℝ) * (X k j : ℝ)| ≤ ∑ _k : κ, m*m := by
        apply Finset.sum_le_sum; intro k hk
        rw [abs_mul]
        exact mul_le_mul (hX _ _) (hX _ _) (abs_nonneg _) (by linarith)
      _ ≤ m^3 := by simp [nsmul_eq_mul]; nlinarith
  have hp : |(A.det : ℝ)| ≤ C := det_abs_bound A (m^3) (by positivity) hA
  have ha (i j : β) : |(A.adjugate i j : ℝ)| ≤ C := by
    rw [Matrix.adjugate_apply]
    apply det_abs_bound _ _ (by positivity)
    intro x y
    by_cases hh : x = j
    · subst x
      simp only [Matrix.updateRow_self]
      have hm3 : 1 ≤ m^3 := by
        calc
          (1:ℝ) = 1^3 := by norm_num
          _ ≤ m^3 := by gcongr; linarith
      by_cases hy : y = i <;> simp [hy] <;> linarith
    · rw [Matrix.updateRow_ne hh]
      exact hA _ _
  have hmul (i : κ) (j : β) : |((X*A.adjugate) i j : ℝ)| ≤ (Fintype.card β : ℝ)*m*C := by
    rw [Matrix.mul_apply]
    push_cast
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      ∑ k : β, |(X i k : ℝ) * (A.adjugate k j : ℝ)| ≤ ∑ _k : β, m*C := by
        apply Finset.sum_le_sum; intro k hk
        rw [abs_mul]
        exact mul_le_mul (hX _ _) (ha _ _) (abs_nonneg _) (by linarith)
      _ = _ := by simp [nsmul_eq_mul]; ring
  intro i j
  change |((A.det • (1 : Matrix κ κ ℤ) - X*A.adjugate*Xᵀ) i j : ℝ)| ≤ _
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
  refine (abs_sub _ _).trans ?_
  have hfirst : |(A.det : ℝ)*((1 : Matrix κ κ ℤ) i j : ℝ)| ≤ C := by
    rw [Matrix.one_apply]
    split <;> simp [hp,hC]
  have hsecond : |((X*A.adjugate*Xᵀ) i j : ℝ)| ≤ (Fintype.card β : ℝ)^2*m^2*C := by
    rw [Matrix.mul_apply]
    push_cast
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      ∑ k : β, |((X*A.adjugate) i k : ℝ) * (X j k : ℝ)| ≤
          ∑ _k : β, ((Fintype.card β : ℝ)*m*C)*m := by
        apply Finset.sum_le_sum; intro k hk
        rw [abs_mul]
        exact mul_le_mul (hmul _ _) (hX _ _) (abs_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring
  calc
    _ ≤ C + (Fintype.card β : ℝ)^2*m^2*C := add_le_add hfirst hsecond
    _ = _ := by unfold gramCutoff C; ring

theorem gramCutoff_mono (m : ℝ) (hm : 2 ≤ m) {r s : ℕ} (h : r ≤ s) :
    gramCutoff m r ≤ gramCutoff m s := by
  unfold gramCutoff
  have hm3 : 1 ≤ m^3 := by
    calc
      (1:ℝ) = 1^3 := by norm_num
      _ ≤ m^3 := by gcongr; linarith
  have hc : (r.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le h
  have hcast : (r : ℝ) ≤ s := by exact_mod_cast h
  calc
    _ ≤ (1+(s : ℝ)^2*m^2) * s.factorial * (m^3)^r := by gcongr
    _ ≤ _ := by gcongr

/-- A bounded witness for every arbitrary field-valued functional, at a height
depending only on dimension and dictionary height (not its cardinality). -/
theorem bounded_detector_of_annihilator
    (G : Finset (κ → ℤ)) (m : ℝ) (hm : 2 ≤ m)
    (hκ : (Fintype.card κ : ℝ) ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (a U : κ → K) (hne : a ⬝ᵥ U ≠ 0) :
    ∃ w : κ → ℤ, Bounded (gramCutoff m (Fintype.card κ)) w ∧ pair w U ≠ 0 ∧
      ∀ g ∈ G, a ⬝ᵥ (fun j => (g j : K)) = 0 → pair w (fun j => (g j : K)) = 0 := by
  classical
  let bad := G.filter fun g => a ⬝ᵥ (fun j => (g j : K)) = 0
  let v : bad → (κ → ℚ) := fun g j => (g.val j : ℚ)
  obtain ⟨S,hS,hcard,hspan,hli⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range v)
  have hh (b : S) : ∃ i : bad, v i = (b : κ → ℚ) := hS b.property
  choose f hf using hh
  let X : Matrix κ S ℤ := fun j b => (f b).val j
  let Y : Matrix κ S K := X.map Int.cast
  let P : Matrix κ κ ℤ := gramProjection X
  have hX (i : κ) (j : S) : |(X i j : ℝ)| ≤ m := hG _ (mem_filter.mp (f j).property).1 i
  have hInd : LinearIndependent ℚ (fun b : S => fun j : κ => (X j b : ℚ)) := by
    have heq : (fun b : S => fun j : κ => (X j b : ℚ)) = (fun b : S => (b : κ → ℚ)) := by
      funext b j
      exact congrFun (hf b) j
    rw [heq]
    exact hli
  have hDet := gram_det_ne_zero X hInd
  have hDetK : (Yᵀ * Y).det ≠ 0 := by
    have hmap : (Xᵀ * X).map (Int.cast : ℤ → K) = Yᵀ * Y :=
      Matrix.map_mul (f := Int.castRingHom K)
    have hd : ((Xᵀ * X).det : K) = (Yᵀ*Y).det :=
      (RingHom.map_det (Int.castRingHom K) _).trans (congrArg Matrix.det hmap)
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
  have hP : P.map (Int.cast : ℤ → K) = gramProjection Y := gramProjection_cast X
  have hnu : (P.map (Int.cast : ℤ → K)) *ᵥ U ≠ 0 := by
    intro h0
    have h := gramProjection_vecMul Y a ha
    rw [hP] at h0
    have hz : a ⬝ᵥ (gramProjection Y *ᵥ U) = 0 := by rw [h0,dotProduct_zero]
    rw [Matrix.dotProduct_mulVec,h,dotProduct_comm,dotProduct_smul,dotProduct_comm U a] at hz
    -- Scalar in the first dot-product argument.
    exact (mul_ne_zero hDetK hne) (by simpa [smul_eq_mul] using hz)
  obtain ⟨i,hi⟩ : ∃ i : κ, (P.map (Int.cast : ℤ → K) *ᵥ U) i ≠ 0 := by
    by_contra! h
    exact hnu (funext h)
  refine ⟨P i,fun j => (gramProjection_bound X m hm hκ hX i j).trans (gramCutoff_mono m hm hcard'),?_,?_⟩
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
    have hpx : gramProjection Y * Y = 0 := gramProjection_mul Y
    have hgy : (fun j : κ => (g j : K)) = Y *ᵥ (fun b => (c b : K)) := by
      funext j
      rw [hcoeff j]
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro b hb
      ring
    have hg0 : gramProjection Y *ᵥ (fun j : κ => (g j : K)) = 0 := by
      rw [hgy,Matrix.mulVec_mulVec,hpx,Matrix.zero_mulVec]
    have hh := congrFun hg0 i
    rw [← hP] at hh
    exact hh

/-- Beyond the explicit dimension threshold, all bounded integer tests
are as strong as *every* field-linear test, simultaneously for any demand. -/
theorem robustHull_exact_at_gramCutoff (G : Finset (κ → ℤ)) (m H : ℝ)
    (q : ℕ) (U : κ → K) (hm : 2 ≤ m) (hκ : (Fintype.card κ : ℝ) ≤ m)
    (hG : ∀ g ∈ G, Bounded m g) (hH : gramCutoff m (Fintype.card κ) ≤ H) :
    RobustHull H q G U ↔ ∀ a : κ → K, a ⬝ᵥ U ≠ 0 →
      q ≤ detectCount G (fun g => a ⬝ᵥ (fun j => (g j : K))) := by
  constructor
  · intro h a ha
    obtain ⟨w,hw,hwu,hwbad⟩ := bounded_detector_of_annihilator G m hm hκ hG a U ha
    refine (h w (fun j => (hw j).trans hH) hwu).trans ?_
    exact detectCount_mono _ _ _ (fun g hg hgw hn => hgw (hwbad g hg hn))
  · intro h w hw hwu
    exact h (fun j => (w j : K)) hwu

variable {ι : Type*} [Fintype ι]

/-- Universal multiplicative tensor recovery at a singly exponential cutoff.
Only the second factor's ambient dimension enters the new cutoff. -/
theorem universal_product_determinantal (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m) (hG : ∀ g ∈ G, Bounded m g)
    (hT : RobustHull (m^3) qF F T)
    (hU : RobustHull (gramCutoff m (Fintype.card κ)) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF*qG ≤ tensorDetectCount F G L := by
  classical
  let a : κ → K := fun j => ∑ i : ι, (L i j : K)*T i
  have hrep (V : κ → K) : a ⬝ᵥ V = tensorPair L T V := by
    unfold dotProduct a tensorPair
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  obtain ⟨w,hw,hwne,hwz⟩ := bounded_detector_of_annihilator G m hm hJ hG a U
    (by rw [hrep]; exact hneq)
  have hn := hU w hw hwne
  refine tensor_count_from_columns F G T L m qF qG hm hJ hL hG hT (hn.trans ?_)
  apply detectCount_mono
  intro g hg hgn hz
  apply hgn
  apply hwz g hg
  rw [hrep]; exact hz

end
#print axioms Nightfall.GLN.Robust.gramProjection_mul
#print axioms Nightfall.GLN.Robust.gramProjection_vecMul
#print axioms Nightfall.GLN.Robust.gramProjection_cast
#print axioms Nightfall.GLN.Robust.gram_det_ne_zero
#print axioms Nightfall.GLN.Robust.det_abs_bound
#print axioms Nightfall.GLN.Robust.gramProjection_bound
#print axioms Nightfall.GLN.Robust.gramCutoff_mono
#print axioms Nightfall.GLN.Robust.bounded_detector_of_annihilator
#print axioms Nightfall.GLN.Robust.robustHull_exact_at_gramCutoff
#print axioms Nightfall.GLN.Robust.universal_product_determinantal

end Nightfall.GLN.Robust
