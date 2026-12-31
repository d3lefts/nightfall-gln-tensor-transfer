module
public import UniformHeightDepth
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Price.Cuts

open Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {F : κ → ι → ℤ} {c : κ → ℝ} {C : ℝ}

def isAffordable (F : κ → ι → ℤ) (c : κ → ℝ) (C : ℝ) (m : ι → ℤ) : Prop :=
  ∃ k, c k ≤ C ∧ F k = m

/-- Extend the span of the affordable offers to a full bounded integer basis
using only vectors of height E≥1. -/
theorem affordable_basis (E : ℤ) (hE : 1 ≤ E)
    (hF : ∀ k, c k ≤ C → Height (E:ℚ) (F k)) :
    ∃ L : Finset (ι → ℤ), L.card = Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)) ∧ (∀ l ∈ L, Height (E:ℚ) l) ∧
      ∀ k, c k ≤ C → liftZ (F k) ∈ Submodule.span ℚ
        (liftZ '' {l | l ∈ L ∧ isAffordable F c C l}) := by
  classical
  let P := fun (x : ℝ) (m : ι → ℤ) =>
    Height (E:ℚ) m ∧ (1 ≤ x ∨ isAffordable F c C m)
  have hm : ∀ {x y m}, x ≤ y → P x m → P y m := by
    intro x y m h ⟨h1,h2⟩
    exact ⟨h1,h2.imp (fun hx => hx.trans h) id⟩
  have hs : ∀ {x y : ℝ}, (∀ _ : Unit, (1:ℝ) ≤ x ↔ (1:ℝ) ≤ y) → ∀ m, P x m ↔ P y m := by
    intro x y h m
    simp only [P,h ()]
  obtain ⟨L,hLc,hLi,hL,hh⟩ :=
    flag_basis_independent (κ := Unit) (fun _ => (1:ℝ)) P hm hs
  have hbound : ∀ l ∈ L, Height (E:ℚ) l := by
    intro l hl; obtain ⟨_,h⟩ := hL l hl; exact h.1
  have hspan : Submodule.span ℚ (liftZ '' (L : Set (ι → ℤ))) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hu : P 1 (unitV i) := by
      refine ⟨fun j => ?_,Or.inl le_rfl⟩
      by_cases h : i=j
      · simpa [unitV,h] using (show (1:ℚ) ≤ E by exact_mod_cast hE)
      · simp [unitV,h]; positivity
    have hv := hh 1 (unitV i) hu
    have hx := Submodule.span_mono (Set.image_mono
      (show {g | g ∈ L ∧ P 1 g} ⊆ (L : Set (ι → ℤ)) from fun _ h => h.1)) hv
    have heq : (Pi.basisFun ℚ ι) i = liftZ (unitV i) := by
      funext j
      by_cases h : i=j <;> simp [liftZ,unitV,Pi.basisFun_apply,Pi.single_apply,h,eq_comm]
    rw [heq]
    exact hx
  have hfull : L.card = Fintype.card ι := by
    have hli : LinearIndependent ℚ (fun l : ↥L => liftZ l.val) := hLi
    have heq := finrank_span_eq_card hli
    have hrange : Set.range (fun l : ↥L => liftZ l.val) = liftZ '' (L : Set (ι → ℤ)) := by
      ext x
      constructor
      · rintro ⟨l,rfl⟩; exact ⟨l.val,l.property,rfl⟩
      · rintro ⟨l,hl,rfl⟩; exact ⟨⟨l,hl⟩,rfl⟩
    rw [hrange,hspan,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at heq
    exact heq.symm
  refine ⟨L,hfull,hLi,hbound,?_⟩
  intro k hk
  have hp : P 0 (F k) := ⟨hF k hk,Or.inr ⟨k,hk,rfl⟩⟩
  have hv := hh 0 (F k) hp
  refine Submodule.span_mono (Set.image_mono ?_) hv
  rintro l ⟨hl,_,he⟩
  exact ⟨hl,he.resolve_left (by norm_num)⟩

/-- Above the explicit cofactor height, a recoverable integral target is
already valid on all real feasible tests, regardless of affine dimension,
dictionary size or target coefficients. -/
theorem high_height_real_valid (E B : ℤ) (hE : 1 ≤ E)
    (hF : ∀ k, c k ≤ C → Height (E:ℚ) (F k))
    (hcut : cofactorBound (Fintype.card ι) E ≤ B) {M : ι → ℤ}
    (h : Near (B:ℚ) (Pool F c C) M) :
    ∀ x ∈ realFeasible (premises B F c C), evalK M x = 0 := by
  obtain ⟨L,hLcard,hLi,hLheight,hLspan⟩ := affordable_basis E hE hF
  obtain ⟨G,hGbound,hGdiag⟩ := integral_dual_bounded L E hE hLcard hLi hLheight
  intro x hx
  have hkill : ∀ l ∈ L, ¬ isAffordable F c C l → Kills (G l) (Pool F c C) := by
    intro l hl hna
    apply kills_iff.mpr
    intro k hk
    have he : evalK (F k) (integral ℚ (G l)) = 0 := by
      apply eval_of_test_span (hLspan k hk)
      rintro u ⟨hu,ha⟩
      have hn : pairZ u (G l) = 0 := by
        by_contra hne
        have hEq := (hGdiag l hl u hu).mp hne
        exact hna (hEq ▸ ha)
      simp [evalK,integral,pairZ] at hn ⊢
      exact_mod_cast hn
    have hh : (pairZ (G l) (F k) : ℚ) = 0 := by
      simpa [evalK,integral,pairZ,mul_comm] using he
    exact_mod_cast hh
  let A : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => evalK M y
      map_add' := ev_add M
      map_smul' := ev_smul M }
  have he := congrArg A (panel_formula L G hLcard hGdiag x)
  change evalK M x = _ at he
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  rw [he]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : isAffordable F c C l.val
  · obtain ⟨k,hk,heq⟩ := hl
    have hz := (premises_real_iff.mp hx).2 k hk
    rw [heq] at hz
    rw [hz,zero_div,zero_mul]
  · have hm : Height (B:ℚ) (G l.val) := by
      intro i
      exact_mod_cast (hGbound l.val l.property i).trans hcut
    have hzero := h (G l.val) hm (hkill l.val l.property hl)
    have he : evalK M (integral ℝ (G l.val)) = 0 := by rw [ev_int,hzero,Int.cast_zero]
    -- The linear map is evaluation against M.
    change _ * evalK M (integral ℝ (G l.val)) = 0
    rw [he,mul_zero]

/-- At the high-height threshold, one literal rounding division always
suffices; the independent cofactor bound is dimension and offer-height only. -/
theorem near_high_height_depth_one_iff (E B : ℤ) (hE : 1 ≤ E)
    (hF : ∀ k, c k ≤ C → Height (E:ℚ) (F k))
    (hcut : cofactorBound (Fintype.card ι) E ≤ B) {M : ι → ℤ} :
    Near (B:ℚ) (Pool F c C) M ↔ DerAt (premises B F c C) 1 M 0 := by
  refine ⟨fun h => real_cut signed_box_at (b:=0) fun x hx => ?_,fun h => near_iff_der.mpr h.forget⟩
  rw [high_height_real_valid E B hE hF hcut h x hx]
  norm_num

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Field K] [CharZero K] {D : κ → Matrix α β ℤ} {p : κ → ℝ}
  {P H : ℝ} {U : Matrix α β K}

theorem matrix_high_height_depth_one_iff (E : ℤ) (hE : 1 ≤ E)
    (hD : ∀ k, p k ≤ P → BddMatrix E (D k))
    (hcut : cofactorBound (Fintype.card (α × β)) E ≤ ⌊H⌋) :
    NearMatrix H (offered D p P) U ↔
      CertificateAt 1 ⌊H⌋ (flat ∘ D) p P (entries U) := by
  have hF : ∀ k, p k ≤ P → Height (E:ℚ) ((flat ∘ D) k) := by
    intro k hk i
    have hh := hD k hk i.1 i.2
    exact_mod_cast hh
  rw [near_matrix_certificate]
  constructor
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j =>
      (near_high_height_depth_one_iff E ⌊H⌋ hE hF hcut).mp (near_iff_der.mpr (h j))⟩
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (h j).forget⟩

#print axioms affordable_basis
#print axioms high_height_real_valid
#print axioms near_high_height_depth_one_iff
#print axioms matrix_high_height_depth_one_iff
end Nightfall.GLN.Price.Cuts
end
