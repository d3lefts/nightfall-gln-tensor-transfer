module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section

/-!
# Cardinality-free tensor transfer and mixed-place coefficient recovery

Input test bounds m^4 and m^7 suffice for output bound m, independently
of dictionary size. A mixed-place product formula then recovers a prescribed
coefficient. Distinct exponent labels suffice to bound the matching pairs
by the smaller summand count.
-/

open scoped BigOperators
open Matrix Kronecker Finset
namespace Nightfall.GLN
noncomputable section
section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]

/-- Evaluate an integer bilinear test on two vectors. -/
def tensorPair (L : ι → κ → ℤ) (T : ι → K) (U : κ → K) : K :=
  ∑ i, ∑ j, (L i j : K) * T i * U j

/-- Pair the test with an integral vector and a real vector. -/
def realPair (L : ι → κ → ℤ) (f : ι → ℤ) (v : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (L i j : ℝ) * (f i : ℝ) * v j

end

namespace Fourier
variable {ι α R K : Type*} [Fintype ι] [CommRing R] [Field K]
/-- All bounded integer tests that vanish on F must vanish on the target. -/
def Hull (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → R) : Prop :=
  ∀ ℓ : ι → ℤ, (∀ i, |(ℓ i : ℝ)| ≤ H) → (∀ f ∈ F, ∑ i, ℓ i * f i = 0) → ∑ i, (ℓ i : R) * T i = 0
end Fourier

/-- Bound the absolute value of each integral entry by B. -/
def BddMatrix {α β : Type*} (B : ℝ) (T : Matrix α β ℤ) : Prop :=
  ∀ i j, |(T i j : ℝ)| ≤ B

/-- The entrywise pairing of an integer test and a matrix. -/
def matrixPair {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j

/-- Require annihilation of the target by every bounded integer test annihilating F. -/
def NearMatrix {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, BddMatrix H ℓ → (∀ f ∈ F, matrixPair ℓ f = 0) → matrixPair ℓ T = 0

open Fourier
section
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K] [CharZero K]

/-- A subdictionary with at most one row per coordinate preserves every height and target. -/
theorem compress_hull (G : Finset (ι → ℤ)) :
    ∃ G₀ : Finset (ι → ℤ), G₀ ⊆ G ∧ G₀.card ≤ Fintype.card ι ∧
      ∀ (H : ℝ) (U : ι → K), Hull H G U ↔ Hull H G₀ U := by sorry

end
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]
/-- At input heights m^4 and m^7, the bilinear test vanishes on the pair of targets. -/
theorem tensor_asymmetric_cardinality_free7
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^7) G U) :
    tensorPair L T U = 0 := by sorry

/-- Tensor products of vectors belong to the output hull at height m. -/
theorem hull_tensor_asymmetric_cardinality_free7
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (D : Finset (ι × κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hD : ∀ f ∈ F, ∀ g ∈ G, (fun p : ι × κ => f p.1 * g p.2) ∈ D)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^7) G U) :
    Fourier.Hull m D (fun p => T p.1 * U p.2) := by sorry

/-- The matrix version uses actual Kronecker products, with no dictionary count restriction. -/
theorem near_kronecker_asymmetric_cardinality_free7 :
    ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^4) F T → NearMatrix (m^7) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by sorry

/-- The same cutoff exponent 7 suffices for both factors. -/
theorem near_kronecker_7 :
    ∃ C : ℕ, C = 7 ∧ ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^C) F T → NearMatrix (m^C) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by sorry

open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
/-- Finite formal sums indexed by real exponents. -/
abbrev Pol (K : Type) [Field K] := AddMonoidAlgebra K ℝ

/-- A weighted log bound at the chosen absolute value, including zero. -/
def HasLogSizeLe {K : Type} [Field K] (v : AbsoluteValue K ℝ) (κ r : ℝ) (x : K) : Prop :=
  x ≠ 0 → κ * log (v x) ≤ r

/-- Use budget d for both the summand count and each dictionary count. -/
def HasBoundedExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H d : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp d ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp d ∧ ∀ f ∈ F, 𝒩 (e i - r) f

/-- A matrix is a Kronecker product with additive input costs. -/
def TensorCost {α β α' β' : Type}
    (N : ℝ → Matrix α β ℤ → Prop) (N' : ℝ → Matrix α' β' ℤ → Prop)
    (z : ℝ) (g : Matrix (α × α') (β × β') ℤ) : Prop :=
  ∃ a b f f', N a f ∧ N' b f' ∧ z = a + b ∧ g = f ⊗ₖ f'

/-- Separate the summand budget t from the per-summand dictionary budget s. -/
def HasSplitExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp t ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp s ∧ ∀ f ∈ F, 𝒩 (e i - r) f

/-- The bounded expansion passes from cutoff 7H on each input to H at output. -/
theorem HasBoundedExpansion.kronecker_7
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    (h : HasBoundedExpansion v κ (7 * H) d 𝒩 T)
    (h' : HasBoundedExpansion v κ (7 * H) d 𝒩' T')
    (hH : 1 ≤ H) (hc : card (α × β) ≤ exp H) (hc' : card (α' × β') ≤ exp H)
    (b : ∀ y f, 𝒩 y f → BddMatrix (exp H) f) (b' : ∀ y f, 𝒩' y f → BddMatrix (exp H) f) :
    HasBoundedExpansion v κ H (d + d)
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by sorry

/-- Split expansions pass from cutoffs 4H and 7H to H with separate additive budgets. -/
theorem HasSplitExpansion.kronecker_cardinality_free7
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H t t' s s' : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasSplitExpansion v κ (4 * H) t s 𝒩 T →
    HasSplitExpansion v κ (7 * H) t' s' 𝒩' T' →
    1 ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → BddMatrix (exp H) f) →
    (∀ y f, 𝒩' y f → BddMatrix (exp H) f) →
    HasSplitExpansion v κ H (t + t') (s + s')
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by sorry

/-- Unrestricted split expansions give a coefficient product formula with an explicit cardinal bound. -/
theorem split_tensor_product_formula_cardinality_free7
    {K α β α' β' P : Type} [Field K] [CharZero K] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [Fintype P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    {κ H c X e : ℝ} {A B t t' s s' x y : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop} {N' : ℝ → Matrix α' β' ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasSplitExpansion (V p) κ (A p) (t p) (s p) (fun z => N (x p + z)) T)
    (h' : ∀ p, HasSplitExpansion (V p) κ (B p) (t' p) (s' p) (fun z => N' (y p + z)) T')
    (hA : ∀ p, 4*H ≤ A p) (hB : ∀ p, 7*H ≤ B p)
    (hκ : 0 ≤ κ) (hH : 1 ≤ H)
    (hc₁ : card (α × β) ≤ exp H) (hc₂ : card (α' × β') ≤ exp H)
    (hc : card ((α × α') × (β × β')) ≤ exp c)
    (hb : ∀ a f, N a f → BddMatrix (exp H) f)
    (hb' : ∀ a f, N' a f → BddMatrix (exp H) f)
    (hX : ∑ p, (x p + y p - X + κ * (H + c + (t p + t' p))) < 0)
    (hT : ∀ i j, ((T ⊗ₖ T') i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F ((T ⊗ₖ T').map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (t p + t' p) * exp (s p + s' p) ∧
      ∀ f ∈ F, TensorCost N N' (X + e) f := by sorry

/-- An absolute value satisfies the strong triangle inequality. -/
def IsUltra {K : Type} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x y, v (x+y) ≤ max (v x) (v y)

/-- A local sum for a single exponent with bounded integral dictionaries. -/
def HasCoefficientSlice {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s e : ℝ)
    (N : ℝ → Matrix α β ℤ → Prop) (M : Matrix α β K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Matrix α β K), card I ≤ exp t ∧
    (∀ a b, M a b = ∑ i, S i a b) ∧ ∀ i, ∃ r F,
      (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
      F.card ≤ exp s ∧ ∀ f ∈ F, N (e-r) f

/-- A split expansion with distinct exponent labels. -/
def HasInjectiveExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s : ℝ)
    (N : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (E : I → ℝ) (S : I → Matrix α β K), Function.Injective E ∧
    card I ≤ exp t ∧ (∀ a b, T a b = ∑ i, single (E i) (S i a b)) ∧
    ∀ i, ∃ r F, (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧
      NearMatrix (exp H) F (S i) ∧ F.card ≤ exp s ∧ ∀ f ∈ F, N (E i-r) f

/-- Only the designated ordinary places pay the summation losses. -/
theorem HasCoefficientSlice.product_formula_mixed
    {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P] [DecidableEq P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {M : Matrix α β K} {κ H c X e : ℝ} {t s x : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop}
    (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasCoefficientSlice (V p) κ H (t p) (s p) e (fun y => N (x p + y)) M)
    (hκ : 0 ≤ κ) (hc : card (α × β) ≤ exp c)
    (hX : ∑ p, (x p - X + if p ∈ arch then κ*(H+c+t p) else 0) < 0)
    (hM : ∀ i j, M i j ∈ O) :
    ∃ F, NearMatrix (exp H) F M ∧
      (F.card : ℝ) ≤ ∑ p, exp (t p) * exp (s p) ∧ ∀ f ∈ F, N (X + e) f := by sorry

/-- A common support set with local coefficient witnesses supplies distinct labels. -/
theorem HasInjectiveExpansion.of_support
    {K α β : Type} [Field K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H t s : ℝ} {N : ℝ → Matrix α β ℤ → Prop} {T : Matrix α β (Pol K)}
    (D : Finset ℝ) (hD : (D.card:ℝ) ≤ exp t)
    (hsupp : ∀ i j, (T i j).coeff.support ⊆ D)
    (hcoeff : ∀ e ∈ D, ∃ r F, (∀ a b, HasLogSizeLe v κ r ((T a b).coeff e)) ∧
      NearMatrix (exp H) F (T.map (·.coeff e)) ∧ F.card ≤ exp s ∧ ∀ f ∈ F, N (e-r) f) :
    HasInjectiveExpansion v κ H t s N T := by sorry

/-- Injective exponent labels bound one tensor coefficient by the smaller input summand count. -/
theorem HasInjectiveExpansion.matched_slice
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H t t' s s' e : ℝ}
    {N : ℝ → Matrix α β ℤ → Prop} {N' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    (h : HasInjectiveExpansion v κ (4*H) t s N T)
    (h' : HasInjectiveExpansion v κ (7*H) t' s' N' T')
    (hH : 1 ≤ H) (hc : card (α × β) ≤ exp H) (hc' : card (α' × β') ≤ exp H)
    (b : ∀ y f, N y f → BddMatrix (exp H) f) (b' : ∀ y f, N' y f → BddMatrix (exp H) f) :
    HasCoefficientSlice v κ H (min t t') (s+s') e (TensorCost N N')
      ((T ⊗ₖ T').map (·.coeff e)) := by sorry

/-- Recover a matched coefficient with mixed absolute values and genuine tensor-cost witnesses. -/
theorem matched_tensor_product_formula_mixed
    {K α β α' β' P : Type} [Field K] [CharZero K] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [Fintype P] [DecidableEq P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    {κ H c X e : ℝ} {A B t t' s s' x y : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop} {N' : ℝ → Matrix α' β' ℤ → Prop}
    (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasInjectiveExpansion (V p) κ (A p) (t p) (s p) (fun z => N (x p + z)) T)
    (h' : ∀ p, HasInjectiveExpansion (V p) κ (B p) (t' p) (s' p) (fun z => N' (y p + z)) T')
    (hA : ∀ p, 4*H ≤ A p) (hB : ∀ p, 7*H ≤ B p)
    (hκ : 0 ≤ κ) (hH : 1 ≤ H)
    (hc₁ : card (α × β) ≤ exp H) (hc₂ : card (α' × β') ≤ exp H)
    (hc : card ((α × α') × (β × β')) ≤ exp c)
    (hb : ∀ a f, N a f → BddMatrix (exp H) f)
    (hb' : ∀ a f, N' a f → BddMatrix (exp H) f)
    (hX : ∑ p, (x p+y p-X+if p∈arch then κ*(H+c+min (t p) (t' p)) else 0) < 0)
    (hT : ∀ i j, ((T ⊗ₖ T') i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F ((T ⊗ₖ T').map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (min (t p) (t' p))*exp (s p+s' p) ∧
      ∀ f ∈ F, TensorCost N N' (X+e) f := by sorry

end
end Nightfall.GLN
