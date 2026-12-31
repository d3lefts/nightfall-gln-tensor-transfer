module
public import HighHeightDepth
public import UniformClosedBound
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Price.Cuts

/-- A common unconditional depth when only ambient dimension and offer
entry height are fixed. It works at every test height and all prices. -/
def offerDepthBudget (d : ℕ) (E : ℤ) : ℕ :=
  2*d.factorial*(cofactorBound d E).toNat^d*((cofactorBound d E).toNat+2)^d+1

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {F : κ → ι → ℤ} {c : κ → ℝ} {C : ℝ} {B : ℤ}

theorem near_uniform_offer_depth_iff (E : ℤ) (hE : 1 ≤ E)
    (hB : 1 ≤ B) (hF : ∀ k, c k ≤ C → Height (E:ℚ) (F k)) {M : ι → ℤ} :
    Near (B:ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C) (offerDepthBudget (Fintype.card ι) E) M 0 := by
  refine ⟨fun h => ?_,fun h => near_iff_der.mpr h.forget⟩
  let d := Fintype.card ι
  let T := cofactorBound d E
  by_cases hc : T ≤ B
  · apply ((near_high_height_depth_one_iff E B hE hF hc).mp h).mono
    unfold offerDepthBudget
    omega
  · have hle : B ≤ T := le_of_lt (lt_of_not_ge hc)
    by_cases hd : d = 0
    · have he : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd
      have hM : M = 0 := funext fun i => (he.false i).elim
      rw [hM]
      exact DerAt.zero
    · have hs := (near_uniform_depth_iff hB).mp h
      apply hs.mono
      apply (uniformDepth_closed_bound d B (by omega) hB).trans
      have hbt := Int.toNat_le_toNat hle
      change 2*d.factorial*B.toNat^d*(B.toNat+2)^d+1 ≤ 2*d.factorial*T.toNat^d*(T.toNat+2)^d+1
      gcongr

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Field K] [CharZero K] {D : κ → Matrix α β ℤ} {p : κ → ℝ}
  {P H : ℝ} {U : Matrix α β K}

theorem matrix_uniform_offer_depth_iff (E : ℤ) (hE : 1 ≤ E)
    (hH : 1 ≤ H) (hD : ∀ k, p k ≤ P → BddMatrix E (D k)) :
    NearMatrix H (offered D p P) U ↔
      CertificateAt (offerDepthBudget (Fintype.card (α × β)) E) ⌊H⌋
        (flat ∘ D) p P (entries U) := by
  have hb : 1 ≤ ⌊H⌋ := Int.le_floor.mpr (by simpa using hH)
  have hF : ∀ k, p k ≤ P → Height (E:ℚ) ((flat ∘ D) k) := by
    intro k hk i
    have hh := hD k hk i.1 i.2
    exact_mod_cast hh
  rw [near_matrix_certificate]
  constructor
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (near_uniform_offer_depth_iff E hE hb hF).mp (near_iff_der.mpr (h j))⟩
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (h j).forget⟩

#print axioms near_uniform_offer_depth_iff
#print axioms matrix_uniform_offer_depth_iff
end Nightfall.GLN.Price.Cuts
end
