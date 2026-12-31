import DeterminantalProduct

open scoped BigOperators Matrix
open Matrix Finset
namespace Nightfall.GLN.Robust
variable {κ β K : Type*} [Fintype κ] [Fintype β] [Field K] [CharZero K]
noncomputable section
set_option maxHeartbeats 300000
variable [DecidableEq κ] [DecidableEq β]

/-- Full column rank over Q yields an integral nonsingular square row minor. -/
theorem integer_row_minor (X : Matrix κ β ℤ)
    (hInd : LinearIndependent ℚ (fun b : β => fun i : κ => (X i b : ℚ))) :
    ∃ e : β ↪ κ, (X.submatrix e id).det ≠ 0 := by
  classical
  let Y : Matrix κ β ℚ := X.map Int.cast
  have hRank : Y.rank = Fintype.card β := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hInd).symm
  obtain ⟨S,hS,hcard,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range Y.row)
  have hSCard : Fintype.card S = Fintype.card β := by
    rw [Fintype.card_coe,hcard,← Matrix.rank_eq_finrank_span_row]
    exact hRank
  let eqv : β ≃ S := Fintype.equivOfCardEq hSCard.symm
  have hf (s : S) : ∃ i : κ, Y.row i = (s : β → ℚ) := hS s.property
  choose f hfv using hf
  have hf_inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← hfv x,← hfv y,h]
  let e : β ↪ κ := ⟨f ∘ eqv,hf_inj.comp eqv.injective⟩
  let C : Matrix β β ℚ := Y.submatrix e id
  have hset : Set.range C.row = (S : Set (β → ℚ)) := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      change Y.row (f (eqv b)) ∈ (S : Set (β → ℚ))
      rw [hfv]; exact (eqv b).property
    · intro hx
      refine ⟨eqv.symm ⟨x,hx⟩,?_⟩
      change Y.row (f (eqv (eqv.symm ⟨x,hx⟩))) = x
      rw [Equiv.apply_symm_apply,hfv]
  have hC : C.rank = Fintype.card β := by
    rw [Matrix.rank_eq_finrank_span_row,hset,hspan,←Matrix.rank_eq_finrank_span_row]
    exact hRank
  have hunit : IsUnit C := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hC)
  have hd : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  refine ⟨e,?_⟩
  intro h
  apply hd
  have hh := RingHom.map_det (Int.castRingHom ℚ) (X.submatrix e id)
  rw [h] at hh
  have hmap : (X.submatrix e id).map (Int.cast : ℤ → ℚ) = C := rfl
  rw [← hmap]
  simpa [RingHom.mapMatrix_apply] using hh.symm

def selectRows {R : Type*} [Zero R] [One R] (e : β ↪ κ) : Matrix β κ R :=
  fun b i => if e b = i then 1 else 0

theorem selectRows_mul {R γ : Type*} [Semiring R] (X : Matrix κ γ R) (e : β ↪ κ) :
    selectRows e * X = X.submatrix e id := by
  ext i j
  simp [Matrix.mul_apply,selectRows,Matrix.submatrix_apply]

def minorProjection {R : Type*} [CommRing R] (X : Matrix κ β R) (e : β ↪ κ) :
    Matrix κ κ R :=
  (X.submatrix e id).det • 1 - X * (X.submatrix e id).adjugate * selectRows e

theorem minorProjection_mul {R : Type*} [CommRing R] (X : Matrix κ β R) (e : β ↪ κ) :
    minorProjection X e * X = 0 := by
  unfold minorProjection
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,
    selectRows_mul,Matrix.mul_assoc X,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,sub_self]

theorem minorProjection_vecMul {R : Type*} [CommRing R] (X : Matrix κ β R) (e : β ↪ κ)
    (a : κ → R) (ha : a ᵥ* X = 0) :
    a ᵥ* minorProjection X e = (X.submatrix e id).det • a := by
  unfold minorProjection
  rw [Matrix.vecMul_sub,Matrix.vecMul_smul,Matrix.vecMul_one,
    ←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul,ha,Matrix.zero_vecMul,Matrix.zero_vecMul,sub_zero]

theorem minorProjection_zero_pivot {R : Type*} [CommRing R] (X : Matrix κ β R)
    (e : β ↪ κ) (b : β) (j : κ) : minorProjection X e (e b) j = 0 := by
  have h : selectRows (R:=R) e * minorProjection X e = 0 := by
    unfold minorProjection
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      ←Matrix.mul_assoc,←Matrix.mul_assoc,selectRows_mul,Matrix.mul_adjugate,
      Matrix.smul_mul,Matrix.one_mul,sub_self]
  rw [selectRows_mul] at h
  exact congrFun (congrFun h b) j

theorem minorProjection_cast (X : Matrix κ β ℤ) (e : β ↪ κ) :
    (minorProjection X e).map (Int.cast : ℤ → K) =
      minorProjection (X.map (Int.cast : ℤ → K)) e := by
  let B := X.submatrix e id
  let φ := Int.castRingHom K
  have hd : (B.det : K) = ((X.map (Int.cast : ℤ → K)).submatrix e id).det := RingHom.map_det φ _
  have hadj : B.adjugate.map (Int.cast : ℤ → K) =
      ((X.map (Int.cast : ℤ → K)).submatrix e id).adjugate := RingHom.map_adjugate φ _
  have hs : (selectRows (R:=ℤ) e).map (Int.cast : ℤ → K) = selectRows e := by
    ext i j; simp [selectRows]
  unfold minorProjection
  change (B.det • (1 : Matrix κ κ ℤ) - X*B.adjugate*selectRows (R:=ℤ) e).map (Int.cast : ℤ → K) = _
  rw [Matrix.map_sub _ (fun _ _ => Int.cast_sub ..)]
  have hm1 : (X * B.adjugate * selectRows (R:=ℤ) e).map (Int.cast : ℤ → K) =
      (X * B.adjugate).map (Int.cast : ℤ → K) * (selectRows (R:=ℤ) e).map (Int.cast : ℤ → K) := Matrix.map_mul (f := φ)
  have hm2 : (X * B.adjugate).map (Int.cast : ℤ → K) =
      X.map (Int.cast : ℤ → K) * B.adjugate.map (Int.cast : ℤ → K) := Matrix.map_mul (f := φ)
  rw [hm1,hm2,hadj,hs]
  congr 1
  ext i j
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul,Int.cast_mul,hd]
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem row_times_adjugate (X : Matrix κ β ℤ) (B : Matrix β β ℤ) (i : κ) (j : β) :
    (X * B.adjugate) i j = (B.updateRow j (X i)).det := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp only [Matrix.mul_apply,Matrix.mulVec_apply, dotProduct, Matrix.row_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring

def minorCutoff (m : ℝ) (r : ℕ) : ℝ := r.factorial * m^r

theorem minorCutoff_mono (m : ℝ) (hm : 1 ≤ m) {r s : ℕ} (h : r ≤ s) :
    minorCutoff m r ≤ minorCutoff m s := by
  unfold minorCutoff
  have hf : (r.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le h
  gcongr

theorem minorProjection_bound (X : Matrix κ β ℤ) (e : β ↪ κ) (m : ℝ) (hm : 1 ≤ m)
    (hX : ∀ i j, |(X i j : ℝ)| ≤ m) :
    ∀ i j, |((minorProjection X e i j : ℤ) : ℝ)| ≤ minorCutoff m (Fintype.card β) := by
  let B := X.submatrix e id
  let C := minorCutoff m (Fintype.card β)
  have hC : 0 ≤ C := by dsimp [C,minorCutoff]; positivity
  have hdet : |(B.det : ℝ)| ≤ C := det_abs_bound B m (by linarith) (fun i j => hX (e i) j)
  have hmulp (i : κ) (b : β) : |((X*B.adjugate) i b : ℝ)| ≤ C := by
    rw [row_times_adjugate]
    apply det_abs_bound _ _ (by linarith)
    intro x y
    by_cases hh : x = b
    · subst x
      simpa using hX i y
    · rw [Matrix.updateRow_ne hh]
      exact hX (e x) y
  have hsel (i j : κ) : (X*B.adjugate*selectRows (R:=ℤ) e) i j =
      ∑ b : β, if e b = j then (X*B.adjugate) i b else 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : e b = j <;> simp [selectRows,h]
  intro i j
  by_cases hip : ∃ b : β, e b = i
  · obtain ⟨b,hb⟩ := hip
    rw [←hb,minorProjection_zero_pivot]
    simpa [C] using hC
  change |(((B.det • (1 : Matrix κ κ ℤ) - X*B.adjugate*selectRows (R:=ℤ) e) i j : ℤ) : ℝ)| ≤ C
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hsel]
  by_cases hj : ∃ b : β, e b = j
  · obtain ⟨b,hb⟩ := hj
    have heq : (∑ x : β, if e x = j then (X*B.adjugate) i x else 0) = (X*B.adjugate) i b := by
      simp [←hb,e.injective.eq_iff]
    rw [heq,Matrix.one_apply]
    have hij : i ≠ j := by
      intro h
      exact hip ⟨b,hb.trans h.symm⟩
    simp [hij,hmulp]
  · have hz : (∑ b : β, if e b = j then (X*B.adjugate) i b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      simp [show e b ≠ j by exact fun h => hj ⟨b,h⟩]
    rw [hz,sub_zero,Matrix.one_apply]
    split <;> simp [hdet,hC]

end
#print axioms Nightfall.GLN.Robust.integer_row_minor
#print axioms Nightfall.GLN.Robust.selectRows_mul
#print axioms Nightfall.GLN.Robust.minorProjection_mul
#print axioms Nightfall.GLN.Robust.minorProjection_vecMul
#print axioms Nightfall.GLN.Robust.minorProjection_zero_pivot
#print axioms Nightfall.GLN.Robust.minorProjection_cast
#print axioms Nightfall.GLN.Robust.row_times_adjugate
#print axioms Nightfall.GLN.Robust.minorCutoff_mono
#print axioms Nightfall.GLN.Robust.minorProjection_bound

end Nightfall.GLN.Robust
