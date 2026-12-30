module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section

/-! Five precise statements of NIGHTFALL's quantitative tensor strengthening.
The Challenge is separate from the proved solution. -/

open scoped BigOperators
open Matrix Kronecker Finset
namespace Nightfall.GLN
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]

def tensorPair (L : ι → κ → ℤ) (T : ι → K) (U : κ → K) : K :=
  ∑ i, ∑ j, (L i j : K) * T i * U j

def realPair (L : ι → κ → ℤ) (f : ι → ℤ) (v : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (L i j : ℝ) * (f i : ℝ) * v j

namespace Fourier
variable {R : Type*} [CommRing R]
def Hull (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → R) : Prop :=
  ∀ ℓ : ι → ℤ, (∀ i, |(ℓ i : ℝ)| ≤ H) → (∀ f ∈ F, ∑ i, ℓ i * f i = 0) → ∑ i, (ℓ i : R) * T i = 0
end Fourier

theorem tensor_asymmetric_field
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^10) G U) :
    tensorPair L T U = 0 := by sorry

def BddMatrix {α β : Type*} (B : ℝ) (T : Matrix α β ℤ) : Prop :=
  ∀ i j, |(T i j : ℝ)| ≤ B

def matrixPair {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j

def NearMatrix {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, BddMatrix H ℓ → (∀ f ∈ F, matrixPair ℓ f = 0) → matrixPair ℓ T = 0

theorem near_kronecker_asymmetric :
    ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      F.card ≤ m → F'.card ≤ m → (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^4) F T → NearMatrix (m^10) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by sorry

theorem near_kronecker_10 :
    ∃ C : ℕ, C = 10 ∧ ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      F.card ≤ m → F'.card ≤ m → (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^C) F T → NearMatrix (m^C) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by sorry

open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
abbrev Pol (K : Type) [Field K] := AddMonoidAlgebra K ℝ

def HasLogSizeLe {K : Type} [Field K] (v : AbsoluteValue K ℝ) (κ r : ℝ) (x : K) : Prop :=
  x ≠ 0 → κ * log (v x) ≤ r

def HasBoundedExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H d : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp d ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp d ∧ ∀ f ∈ F, 𝒩 (e i - r) f

theorem HasBoundedExpansion.kronecker_asymmetric
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasBoundedExpansion v κ (4 * H) d 𝒩 T →
    HasBoundedExpansion v κ (10 * H) d 𝒩' T' →
    1 ≤ H → d ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → BddMatrix (exp H) f) →
    (∀ y f, 𝒩' y f → BddMatrix (exp H) f) →
    HasBoundedExpansion v κ H (d + d)
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by sorry

theorem HasBoundedExpansion.kronecker_10
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    (h : HasBoundedExpansion v κ (10 * H) d 𝒩 T)
    (h' : HasBoundedExpansion v κ (10 * H) d 𝒩' T')
    (hH : 1 ≤ H) (hd : d ≤ H) (hc : card (α × β) ≤ exp H) (hc' : card (α' × β') ≤ exp H)
    (b : ∀ y f, 𝒩 y f → BddMatrix (exp H) f) (b' : ∀ y f, 𝒩' y f → BddMatrix (exp H) f) :
    HasBoundedExpansion v κ H (d + d)
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by sorry

end
end Nightfall.GLN
