module
public import RankOneDepth
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Fintype.Perm
@[expose] public section
noncomputable section

namespace Nightfall.GLN.Price.Cuts

def cofactorBound (d : ℕ) (B : ℤ) : ℤ := ((d-1).factorial : ℤ)*B^(d-1)

open Finset

/-- Standard Leibniz bound checked for integer matrices. -/
theorem determinant_height_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : ℤ) (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (Fintype.card ι).factorial * B^(Fintype.card ι) := by
  classical
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hterm (σ : Equiv.Perm ι) :
      |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ k, A (σ k) k| ≤ B^(Fintype.card ι) := by
    rw [abs_mul,Equiv.Perm.sign_abs,one_mul,Finset.abs_prod]
    calc
      _ ≤ ∏ _k : ι, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => hA (σ k) k)
      _ = _ := by simp
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, B^(Fintype.card ι) := Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by simp [Fintype.card_perm]

/-- Exact cofactor determinant size, losing only the factorial of d−1 rather
than the factorial of d. No assumptions on target coefficients or rank. -/
theorem cofactor_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (i j : ι) :
    |A.adjugate i j| ≤ cofactorBound (Fintype.card ι) B := by
  classical
  haveI : Nonempty ι := ⟨i⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  let e : ι ≃ Fin (n+1) := Fintype.equivOfCardEq (by simpa using hn)
  let A' := Matrix.reindex e e A
  have he : A'.adjugate (e i) (e j) = A.adjugate i j := by
    simp [A',Matrix.adjugate_reindex,Matrix.reindex_apply]
  rw [←he,Matrix.adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_pow]
  norm_num
  have hh := determinant_height_bound (A'.submatrix (e j).succAbove (e i).succAbove) B
    (fun a b => hA _ _)
  simpa [cofactorBound, hn] using hh

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One simultaneous integral dual of the bounded test panel with an explicit
cofactor bound. The exact price panel is unchanged. -/
theorem integral_dual_bounded (L : Finset (ι → ℤ)) (B : ℤ) (hB : 1 ≤ B)
    (hc : L.card = Fintype.card ι) (hi : LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)))
    (hh : ∀ l ∈ L, Height (B : ℚ) l) :
    ∃ G : (ι → ℤ) → (ι → ℤ),
      (∀ l ∈ L, ∀ i, |G l i| ≤ cofactorBound (Fintype.card ι) B) ∧
      (∀ l ∈ L, ∀ v ∈ L, pairZ v (G l) ≠ 0 ↔ v = l) := by
  classical
  obtain ⟨G0,hG0⟩ := integral_dual L hc hi
  let e : ↥L ≃ ι := Fintype.equivOfCardEq (by simpa using hc)
  let A : Matrix ↥L ↥L ℤ := fun l j => l.val (e j)
  let W : Matrix ↥L ↥L ℤ := fun j l => G0 l.val (e j)
  have hAW (v l : ↥L) : (A*W) v l = pairZ v.val (G0 l.val) := by
    simp only [Matrix.mul_apply,A,W,pairZ]
    exact Equiv.sum_comp e (fun i => v.val i * G0 l.val i)
  have hdiag : A*W = Matrix.diagonal (fun l : ↥L => pairZ l.val (G0 l.val)) := by
    ext v l
    rw [hAW,Matrix.diagonal_apply]
    split
    · next h => rw [h]
    · next h =>
      by_contra hn
      apply h
      exact Subtype.ext ((hG0 l.val l.property v.val v.property).mp hn)
  have hdet : A.det ≠ 0 := by
    have hn : (A*W).det ≠ 0 := by
      rw [hdiag,Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun l _ => (hG0 l.val l.property l.val l.property).mpr rfl)
    rw [Matrix.det_mul] at hn
    exact left_ne_zero_of_mul hn
  let G : (ι → ℤ) → ι → ℤ := fun l i =>
    if h : l ∈ L then A.adjugate (e.symm i) ⟨l,h⟩ else 0
  refine ⟨G,?_,?_⟩
  · intro l hl i
    simp only [G,hl,dif_pos]
    have hA : ∀ a b, |A a b| ≤ B := by
      intro a b
      exact_mod_cast hh a.val a.property (e b)
    simpa [Fintype.card_coe,hc] using cofactor_bound A B hB hA (e.symm i) (⟨l,hl⟩ : ↥L)
  · intro l hl v hv
    have hp : pairZ v (G l) = (A*A.adjugate) (⟨v,hv⟩ : ↥L) (⟨l,hl⟩ : ↥L) := by
      rw [Matrix.mul_apply]
      simp only [A,G,hl,dif_pos,pairZ]
      have he := Equiv.sum_comp e (fun i => v i * A.adjugate (e.symm i) (⟨l,hl⟩ : ↥L))
      simpa using he.symm
    rw [hp,Matrix.mul_adjugate]
    simp [Matrix.one_apply,hdet,Subtype.ext_iff]

variable {κ : Type} [Fintype κ] {F : κ → ι → ℤ} {c : κ → ℝ} {B : ℤ}

/-- The same universal simultaneous panel admits cofactor-bounded original
integer certificate directions. -/
theorem paired_bounded (hB : 1 ≤ B) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L G, Paired B F c L G ∧
      ∀ l ∈ L, ∀ i, |G l i| ≤ cofactorBound (Fintype.card ι) B := by
  obtain ⟨L,hc,hi,hl,hh⟩ := simultaneous_tests_sharp hB F c
  obtain ⟨G,hbound,hd⟩ := integral_dual_bounded L B hB hc hi hl
  refine ⟨L,G,⟨hc,hl,hd,?_⟩,hbound⟩
  intro l h
  by_cases ht : hitPrice F c l = ⊤
  · exact Or.inl ht
  obtain ⟨p,hp⟩ : ∃ p : ℝ, hitPrice F c l = ↑p := by
    generalize hitPrice F c l = q at *
    cases q with
    | top => contradiction
    | coe p => exact ⟨p,rfl⟩
  refine Or.inr ⟨p,hp,near_iff_der.mp ?_⟩
  have hr : Recovers B F c p (liftZ (G l)) := by
    apply (hh ℚ _ _).mpr
    intro v hv hn
    have he : (pairZ v (G l) : ℚ) ≠ 0 := by simpa [evalK,liftZ,pairZ] using hn
    have hv' := (hd l h v hv).mp (by exact_mod_cast he)
    subst v
    exact hitPrice_le_iff.mp hp.le
  intro x hx ha
  have he : (pairZ x (G l) : ℚ) = 0 := by simpa [evalK,liftZ,pairZ] using hr x hx ha
  exact_mod_cast he

/-- Common height-dependent depth for all dual directions; no target coefficient
or dictionary cardinality enters this number. -/
def uniformCore (d : ℕ) (B : ℤ) : ℕ :=
  (B * (d:ℤ) * cofactorBound d B).toNat *
    (flatDepth (fun _ => 2*B.toNat) d + 1)

def uniformDepth (d : ℕ) (B : ℤ) : ℕ := uniformCore d B + 1

theorem bounded_target_depth {C : ℝ} {M : ι → ℤ}
    (hB : 1 ≤ B) (h : Near (B : ℚ) (Pool F c C) M)
    (hM : ∀ i, |M i| ≤ cofactorBound (Fintype.card ι) B) :
    DerAt (premises B F c C) (uniformCore (Fintype.card ι) B) M 0 := by
  apply (boxed_depth h).mono
  unfold uniformCore
  apply Nat.mul_le_mul_right
  apply Int.toNat_le_toNat
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by omega)
  calc
    _ ≤ ∑ _i : ι, cofactorBound (Fintype.card ι) B := Finset.sum_le_sum fun i _ => hM i
    _ = _ := by simp [nsmul_eq_mul]

/-- All prices and all integral targets admit a common syntactic depth at
fixed ambient dimension and integer height. This unconditional estimate
does not rely on an integer-free-body width bound. -/
theorem near_uniform_depth_iff (hB : 1 ≤ B) {C : ℝ} {M : ι → ℤ} :
    Near (B : ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C) (uniformDepth (Fintype.card ι) B) M 0 := by
  refine ⟨fun h => ?_,fun h => near_iff_der.mpr h.forget⟩
  obtain ⟨L,G,a,hG⟩ := paired_bounded hB F c
  let N := uniformCore (Fintype.card ι) B
  let S := premises B F c C
  have hrec : Recovers B F c C (integral ℝ M) := by
    intro l hl ha
    rw [ev_int]
    have he := h l hl ha
    rw [show pairZ M l = pairZ l M by simp [pairZ,mul_comm]]
    exact_mod_cast he
  have hp := a.price_iff.mp hrec
  have hGc (l : ι → ℤ) (hl : l ∈ L) (hc : hitPrice F c l ≤ ↑C) :
    DerAt S N (G l) 0 ∧ DerAt S N (-G l) 0 := by
    have hn := near_iff_der.mpr (a.derive hl hc)
    refine ⟨bounded_target_depth hB hn (hG l hl),?_⟩
    apply bounded_target_depth hB _ (by intro i; simpa only [Pi.neg_apply,abs_neg] using hG l hl i)
    intro v hv ha
    rw [dot_neg,hn v hv ha,neg_zero]
  have hzero : ∀ x ∈ realFeasible (stage S N), evalK M x = 0 := by
    intro x hx
    let E : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ i, z i * x i
        map_add' := by
          intro z w
          simp [add_mul,Finset.sum_add_distrib]
        map_smul' := by
          intro q z
          simp [Finset.mul_sum,mul_assoc] }
    have he := congrArg E (panel_formula L G a.size a.diagonal (integral ℝ M))
    change evalK M x = _ at he
    rw [map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    rw [he]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hn : evalK l.val (integral ℝ M) = 0
    · rw [hn,zero_div,zero_mul]
    · have hc := hitPrice_le_iff.mpr (panelPrice_le.mp hp l.val l.property hn)
      obtain ⟨hu,hd⟩ := hGc l.val l.property hc
      have h1 := hx _ _ hu
      have h2 := hx _ _ hd
      rw [minus_ev] at h2
      simp only [Int.cast_zero] at h1 h2
      have hz : evalK (G l.val) x = 0 := by
        linarith
      change _ * evalK (G l.val) x = 0
      rw [hz,mul_zero]
  have hbox : BoxAt (stage S N) 0 (fun _ => -B) (fun _ => B) := by
    intro i
    exact ⟨.hyp ((signed_box_at (k := N) (F := F) (c := c) (C := C) (B := B) i).1),
      .hyp ((signed_box_at (k := N) (F := F) (c := c) (C := C) (B := B) i).2)⟩
  exact (real_cut hbox (b := 0) fun x hx => by rw [hzero x hx]; norm_num).of_stage

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Field K] [CharZero K] {D : κ → Matrix α β ℤ}
  {p : κ → ℝ} {C H : ℝ} {U : Matrix α β K}

theorem matrix_uniform_depth_iff (hH : 1 ≤ H) :
    NearMatrix H (offered D p C) U ↔
      CertificateAt (uniformDepth (Fintype.card (α × β)) ⌊H⌋) ⌊H⌋
        (flat ∘ D) p C (entries U) := by
  have hb : 1 ≤ ⌊H⌋ := Int.le_floor.mpr (by simpa using hH)
  rw [near_matrix_certificate]
  constructor
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (near_uniform_depth_iff hb).mp (near_iff_der.mpr (h j))⟩
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (h j).forget⟩

#print axioms bounded_target_depth
#print axioms near_uniform_depth_iff
#print axioms matrix_uniform_depth_iff

#print axioms determinant_height_bound
#print axioms cofactor_bound
#print axioms integral_dual_bounded
#print axioms paired_bounded

end Nightfall.GLN.Price.Cuts
end
