module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section

/-! Eleven precise statements of NIGHTFALL's quantitative tensor strengthening.
The Challenge is separate from the proved solution. -/

open scoped BigOperators
open Matrix Kronecker Finset
namespace Nightfall.GLN
noncomputable section

namespace Fourier
def Hull.{u_1, u_3} {ι : Type u_1} {R : Type u_3} [Fintype ι] [CommRing R] (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → R) : Prop :=
  ∀ ℓ : ι → ℤ, (∀ i, |(ℓ i : ℝ)| ≤ H) → (∀ f ∈ F, ∑ i, ℓ i * f i = 0) → ∑ i, (ℓ i : R) * T i = 0
end Fourier

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [charK : CharZero K]

def tensorPair (L : ι → κ → ℤ) (T : ι → K) (U : κ → K) : K :=
  ∑ i, ∑ j, (L i j : K) * T i * U j

def realPair (L : ι → κ → ℤ) (f : ι → ℤ) (v : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (L i j : ℝ) * (f i : ℝ) * v j


include charK in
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

end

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

theorem HasBoundedExpansion.product_formula
    {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {κ H c X : ℝ} {d x : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasBoundedExpansion (V p) κ H (d p) (fun y => N (x p + y)) T)
    (hκ : 0 ≤ κ) (hc : card (α × β) ≤ exp c)
    (hX : ∑ p, (x p - X + κ * (H + c + d p)) < 0) (e : ℝ)
    (hT : ∀ i j, (T i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F (T.map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (d p) * exp (d p) ∧ ∀ f ∈ F, N (X + e) f := by sorry

def TensorCost {α β α' β' : Type}
    (N : ℝ → Matrix α β ℤ → Prop) (N' : ℝ → Matrix α' β' ℤ → Prop)
    (z : ℝ) (g : Matrix (α × α') (β × β') ℤ) : Prop :=
  ∃ a b f f', N a f ∧ N' b f' ∧ z = a + b ∧ g = f ⊗ₖ f'

theorem HasBoundedExpansion.kronecker_unequal
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d d' : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasBoundedExpansion v κ (4 * H) d 𝒩 T →
    HasBoundedExpansion v κ (10 * H) d' 𝒩' T' →
    1 ≤ H → d ≤ H → d' ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → BddMatrix (exp H) f) →
    (∀ y f, 𝒩' y f → BddMatrix (exp H) f) →
    HasBoundedExpansion v κ H (d + d')
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by sorry

theorem tensor_product_formula
    {K α β α' β' P : Type} [Field K] [CharZero K] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [Fintype P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    {κ H c X e : ℝ} {A B d d' x y : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop} {N' : ℝ → Matrix α' β' ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasBoundedExpansion (V p) κ (A p) (d p) (fun z => N (x p + z)) T)
    (h' : ∀ p, HasBoundedExpansion (V p) κ (B p) (d' p) (fun z => N' (y p + z)) T')
    (hA : ∀ p, 4*H ≤ A p) (hB : ∀ p, 10*H ≤ B p)
    (hκ : 0 ≤ κ) (hH : 1 ≤ H) (hd : ∀ p, d p ≤ H) (hd' : ∀ p, d' p ≤ H)
    (hc₁ : card (α × β) ≤ exp H) (hc₂ : card (α' × β') ≤ exp H)
    (hc : card ((α × α') × (β × β')) ≤ exp c)
    (hb : ∀ a f, N a f → BddMatrix (exp H) f)
    (hb' : ∀ a f, N' a f → BddMatrix (exp H) f)
    (hX : ∑ p, (x p + y p - X + κ * (H + c + (d p + d' p))) < 0)
    (hT : ∀ i j, ((T ⊗ₖ T') i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F ((T ⊗ₖ T').map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (d p + d' p) * exp (d p + d' p) ∧
      ∀ f ∈ F, TensorCost N N' (X + e) f := by sorry

def HasSplitExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp t ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp s ∧ ∀ f ∈ F, 𝒩 (e i - r) f

theorem HasSplitExpansion.kronecker
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H t t' s s' : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasSplitExpansion v κ (4 * H) t s 𝒩 T →
    HasSplitExpansion v κ (10 * H) t' s' 𝒩' T' →
    1 ≤ H → s ≤ H → s' ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → BddMatrix (exp H) f) →
    (∀ y f, 𝒩' y f → BddMatrix (exp H) f) →
    HasSplitExpansion v κ H (t + t') (s + s')
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by sorry

theorem HasSplitExpansion.product_formula
    {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {κ H c X : ℝ} {t s x : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasSplitExpansion (V p) κ H (t p) (s p) (fun y => N (x p + y)) T)
    (hκ : 0 ≤ κ) (hc : card (α × β) ≤ exp c)
    (hX : ∑ p, (x p - X + κ * (H + c + t p)) < 0) (e : ℝ)
    (hT : ∀ i j, (T i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F (T.map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (t p) * exp (s p) ∧ ∀ f ∈ F, N (X + e) f := by sorry

theorem split_tensor_product_formula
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
    (hA : ∀ p, 4*H ≤ A p) (hB : ∀ p, 10*H ≤ B p)
    (hκ : 0 ≤ κ) (hH : 1 ≤ H) (hs : ∀ p, s p ≤ H) (hs' : ∀ p, s' p ≤ H)
    (hc₁ : card (α × β) ≤ exp H) (hc₂ : card (α' × β') ≤ exp H)
    (hc : card ((α × α') × (β × β')) ≤ exp c)
    (hb : ∀ a f, N a f → BddMatrix (exp H) f)
    (hb' : ∀ a f, N' a f → BddMatrix (exp H) f)
    (hX : ∑ p, (x p + y p - X + κ * (H + c + (t p + t' p))) < 0)
    (hT : ∀ i j, ((T ⊗ₖ T') i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F ((T ⊗ₖ T').map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (t p + t' p) * exp (s p + s' p) ∧
      ∀ f ∈ F, TensorCost N N' (X + e) f := by sorry

end
end Nightfall.GLN
