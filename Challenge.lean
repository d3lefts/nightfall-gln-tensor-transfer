module
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Compact
@[expose] public section

/-!
# Exact prices and positive-depth compression for bounded integer tests
The test box and the affordable equations define the initial real body.
Integer recovery requires vanishing on all its integral points. We compare
literal proofs, geometric Chvátal–Gomory closures and a common price formula.
The single-equation theorem preserves each positive proof stage and closure.
Only the quantitative upper implications assume the displayed flatness bound.
The final support implications do not assert existence of an extremal body.
-/
noncomputable section

/-! ## Rational residuals and integral shifts -/

namespace Nightfall.GLN
/-- The integer matrix lies in the centered box of radius B. -/
def BddMatrix {α β : Type*} (B : ℝ) (T : Matrix α β ℤ) : Prop :=
  ∀ i j, |(T i j : ℝ)| ≤ B
/-- Entrywise pairing after casting the test to the coefficient ring. -/
def matrixPair {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j
/-- Every bounded integral test killing all offers kills the target. -/
def NearMatrix {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, BddMatrix H ℓ → (∀ f ∈ F, matrixPair ℓ f = 0) → matrixPair ℓ T = 0

namespace Price
variable {ι : Type} [Fintype ι]
/-- Coordinatewise embedding of integers into rationals. -/
def liftZ (x : ι → ℤ) : ι → ℚ := fun i => x i
/-- Dot product of two integer vectors. -/
def pairZ (w m : ι → ℤ) : ℤ := ∑ i, w i * m i
/-- An integer linear form evaluated on a rational vector. -/
def pair (w : ι → ℤ) (x : ι → ℚ) : ℚ := ∑ i, (w i : ℚ) * x i
/-- Ordinary sum of absolute values. -/
def mass (x : ι → ℚ) : ℚ := ∑ i, |x i|
/-- Coordinatewise absolute bound on an integral test. -/
def Height (B : ℚ) (w : ι → ℤ) : Prop := ∀ i, |(w i : ℚ)| ≤ B
/-- The form vanishes throughout the rational subspace. -/
def Kills (w : ι → ℤ) (A : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ x ∈ A, pair w x = 0
/-- Recovery against all bounded integral forms vanishing on A. -/
def Near (B : ℚ) (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) : Prop :=
  ∀ w, Height B w → Kills w A → pairZ w M = 0
/-- Some integral form takes value one. -/
def Primitive (w : ι → ℤ) : Prop := ∃ z, pairZ w z = 1
/-- An ordinary residual and a positive divisor represent one quotient class. -/
def Shifts (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) (r : ι → ℚ) (g : ℤ) (z : ι → ℤ) : Prop :=
  0 < g ∧ liftZ M - r ∈ A ∧ liftZ M - (g : ℚ) • liftZ z ∈ A
/-- Each prime may use its own rational representative of the same coefficient. -/
def FiniteBounds (S : Finset ℕ) (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ)
    (t : ℕ → ℚ) : Prop :=
  ∀ p ∈ S, 0 ≤ t p ∧ ∃ r, liftZ M - r ∈ A ∧ ∀ i, padicNorm p (r i) ≤ t p
/-- Ordinary and finite places may use completely different shifts. -/
def Products (B : ℚ) (S : Finset ℕ) (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) : Set ℚ :=
  {v | ∃ r t, liftZ M - r ∈ A ∧ FiniteBounds S A M t ∧ v = B * mass r * ∏ p ∈ S, t p}
/-- Witnesses for simultaneous equality in the ordinary and integral bounds. -/
structure Matches (A : Submodule ℚ (ι → ℚ)) (M w : ι → ℤ) (W : ℚ) : Prop where
  kills : Kills w A
  height : Height W w
  pos : 0 < W
  detect : pairZ w M ≠ 0
  ordinary : ∃ r, liftZ M - r ∈ A ∧ mass r = |(pairZ w M : ℚ)| / W
  integral : ∃ z, liftZ M - (pairZ w M : ℚ) • liftZ z ∈ A
section
variable {ι : Type} [Fintype ι] {B W : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {w M : ι → ℤ} {S : Finset ℕ}
/-- A product strictly below one implies recovery. -/
theorem recover_of_product (hS : ∀ p ∈ S, Nat.Prime p) {v : ℚ}
    (hv : v ∈ Products B S A M) (h : v < 1) : Near B A M := by sorry

/-- Exact equality criterion for the lower bound set by a detecting form. -/
theorem optimal_iff (hB : 0 < B) (hW : 0 < W) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : Kills w A) (hw : Height W w) (hn : pairZ w M ≠ 0) :
    IsLeast (Products B S A M) (B / W) ↔
      (pairZ w M).natAbs.primeFactors ⊆ S ∧ Matches A M w W := by sorry
end
section
variable {ι : Type} [Fintype ι] {B : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {M z : ι → ℤ} {g : ℤ} {r : ι → ℚ} {S : Finset ℕ} {t : ℕ → ℚ}
/-- One positive divisor suffices at every strict product threshold. -/
theorem product_iff_shift {T : ℚ} (hB : 0 ≤ B) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∃ v ∈ Products B S A M, v < T) ↔
      ∃ r g z, Shifts A M r g z ∧ g.natAbs.primeFactors ⊆ S ∧ B * mass r < T * g := by sorry
end
section
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [LinearOrder α]
  {F : κ → ι → ℤ} {c : κ → α} {M l : ι → ℤ}
  {C : α} {B W : ℚ} {r : ι → ℚ} {g : ℤ} {z : ι → ℤ}
/-- Rational span of all offers priced at most C. -/
def Pool (F : κ → ι → ℤ) (c : κ → α) (C : α) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ {x | ∃ k, c k ≤ C ∧ liftZ (F k) = x}
/-- C succeeds and every strictly smaller price fails. -/
def Exact (B : ℚ) (F : κ → ι → ℤ) (c : κ → α) (M : ι → ℤ) (C : α) : Prop :=
  Near B (Pool F c C) M ∧ ∀ D < C, ¬ Near B (Pool F c D) M
end
section
variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
/-- Flatten a matrix into a vector indexed by row and column pairs. -/
def flat (M : Matrix α β ℤ) : α × β → ℤ := fun i => M i.1 i.2
/-- All matrices quoted at or below the given cap. -/
def offered (F : κ → Matrix α β ℤ) (c : κ → ℝ) (C : ℝ) : Finset (Matrix α β ℤ) := by
  classical
  exact (Finset.univ.filter (fun k => c k ≤ C)).image F
end

/-! ## Derivations, closures and one-equation compression -/

namespace Cuts
/-- A rule pairs an integral normal with an integral upper bound. -/
abbrev Rules (ι : Type) := (ι → ℤ) → ℤ → Prop
/-- A finite derivation of the inequality l · f ≤ b from the inequalities S. -/
inductive Der {ι : Type} (S : Rules ι) : (ι → ℤ) → ℤ → Prop
  | hyp {f b} : S f b → Der S f b
  | zero : Der S 0 0
  | add {f g b c} : Der S f b → Der S g c → Der S (f + g) (b + c)
  | scale {f b} (d : ℤ) : 0 ≤ d → Der S f b → Der S (d • f) (d * b)
  | weak {f b c} : Der S f b → b ≤ c → Der S f c
  | cut {f b c} (d : ℤ) : 0 < d → Der S (d • f) b → b < d * (c + 1) → Der S f c
/-- Finite derivation with at most n nested divisions. -/
inductive DerAt {ι : Type} (S : Rules ι) : ℕ → (ι → ℤ) → ℤ → Prop
  | hyp {n f b} : S f b → DerAt S n f b
  | zero {n} : DerAt S n 0 0
  | add {n f g b c} : DerAt S n f b → DerAt S n g c → DerAt S n (f + g) (b + c)
  | scale {n f b} (d : ℤ) : 0 ≤ d → DerAt S n f b → DerAt S n (d • f) (d * b)
  | weak {n f b c} : DerAt S n f b → b ≤ c → DerAt S n f c
  | cut {n f b c} (d : ℤ) : 0 < d → DerAt S n (d • f) b → b < d * (c + 1) →
      DerAt S (n + 1) f c
section
variable {ι : Type} {S T : Rules ι} {f g : ι → ℤ} {b c : ℤ}
/-- Adjoin one upper bound to the input system. -/
def extra (S : Rules ι) (a : ι → ℤ) (u : ℤ) : Rules ι :=
  fun f b => S f b ∨ (f = a ∧ b = u)
variable [Fintype ι]
/-- An integral test satisfies all input inequalities. -/
def Valid (S : Rules ι) (l : ι → ℤ) : Prop :=
  ∀ f b, S f b → pairZ l f ≤ b
/-- Coordinate form selecting entry i. -/
def unitV [DecidableEq ι] (i : ι) : ι → ℤ := fun j => if i = j then 1 else 0
end
section
variable {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder γ]
  {F : κ → ι → ℤ} {c : κ → γ} {C : γ} {B : ℤ} {l M : ι → ℤ}
/-- Signed box constraints and both signs of each affordable equation. -/
def premises (B : ℤ) (F : κ → ι → ℤ) (c : κ → γ) (C : γ) : Rules ι :=
  fun f b => (b = B ∧ ∃ i, f = unitV i ∨ f = -unitV i) ∨
    (b = 0 ∧ ∃ k, c k ≤ C ∧ (f = F k ∨ f = -F k))
end
section
variable {ι κ K : Type} [Fintype ι] [Field K]
  {B : ℤ} {F : κ → ι → ℤ} {c : κ → ℝ} {C : ℝ} {T : ι → K}
/-- Evaluate an integral form over a field. -/
def evalK (l : ι → ℤ) (T : ι → K) : K := ∑ i, (l i : K) * T i
/-- Every bounded integral annihilator of the pool kills the target. -/
def Recovers (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) (C : ℝ) (T : ι → K) : Prop :=
  ∀ l, Height (B : ℚ) l → Kills l (Pool F c C) → evalK l T = 0
/-- Cast an integer vector into the field of coefficients. -/
def integral (K : Type) [Field K] (m : ι → ℤ) : ι → K := fun i => m i
/-- Linear span after casting integral generators. -/
def generated (K : Type) [Field K] (s : Set (ι → ℤ)) :=
  Submodule.span K (integral K '' s)
end
section
variable {ι : Type} {S T : Rules ι} {a f : ι → ℤ} {u b c : ℤ} {n k m : ℕ}
/-- Every inequality available at the specified nesting depth. -/
def stage (S : Rules ι) (k : ℕ) : Rules ι := DerAt S k
/-- The original inequalities together with both signs of an equation. -/
def face (S : Rules ι) (a : ι → ℤ) (u : ℤ) : Rules ι :=
  extra (extra S a u) (-a) (-u)
/-- Two-sided integral coordinate bounds available after k rounds. -/
def BoxAt [DecidableEq ι] (S : Rules ι) (k : ℕ) (lo hi : ι → ℤ) : Prop :=
  ∀ i, DerAt S k (unitV i) (hi i) ∧ DerAt S k (-unitV i) (-lo i)
end
/-- The real points satisfying all displayed inequalities. -/
def realFeasible {ι : Type} [Fintype ι] (S : Rules ι) : Set (ι → ℝ) :=
  {x | ∀ f b, S f b → evalK f x ≤ (b : ℝ)}
section
variable {ι : Type} [Fintype ι] {S : Rules ι}
    {n : ℕ} {f : ι → ℤ} {b : ℤ} {x : ι → ℝ}
/-- Impose all rounded upper bounds for integral normals. -/
def cgClosure (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | ∀ (f : ι → ℤ) (b : ℤ), (∃ u : ℝ, u < (b : ℝ) + 1 ∧ ∀ y ∈ K, evalK f y ≤ u) →
    evalK f x ≤ (b : ℝ)}
variable [DecidableEq ι] {lo hi : ι → ℤ}
/-- The feasible set of every literal stage is exactly the corresponding closure. -/
theorem realFeasible_stage (hb : BoxAt S 0 lo hi) (k : ℕ) :
    realFeasible (stage S k) = cgClosure^[k] (realFeasible S) := by sorry
end
/-- Finitely many depth-one consequences suffice for every receiving system. -/
theorem stage_one_finite {ι : Type} [Fintype ι] {S : Rules ι}
    (hS : Set.Finite {p : (ι → ℤ) × ℤ | S p.1 p.2}) :
    ∃ A : Finset ((ι → ℤ) × ℤ), (∀ p ∈ A, DerAt S 1 p.1 p.2) ∧
      ∀ T : Rules ι, (∀ p ∈ A, DerAt T 1 p.1 p.2) →
        ∀ f b, DerAt S 1 f b → DerAt T 1 f b := by sorry

namespace Merge
open Filter
variable {ι : Type} {S T : Rules ι} {u v f : ι → ℤ} {c t d C N : ℤ} {n : ℕ}
/-- Adjoin two signed homogeneous equations. -/
def Joined (S : Rules ι) (u v : ι → ℤ) := face (face S u 0) v 0
/-- Adjoin their single signed integer combination. -/
def Packed (S : Rules ι) (u v : ι → ℤ) (N : ℤ) := face S (u + N • v) 0
/-- Only finitely many input inequalities are present. -/
def Small (S : Rules ι) : Prop := Set.Finite {p : (ι → ℤ) × ℤ | S p.1 p.2}
variable [Fintype ι]
/-- Every sufficiently large multiplier preserves all positive stages simultaneously. -/
theorem merge_all (hs : Small S) (hp : DerAt S 0 u C) (hm : DerAt S 0 (-u) C)
    (hC : 0 ≤ C) (v : ι → ℤ) :
    ∀ᶠ N : ℤ in atTop, ∀ n : ℕ, 1 ≤ n →
      stage (Joined S u v) n = stage (Packed S u v N) n := by sorry
variable [DecidableEq ι] {lo hi : ι → ℤ}
/-- Adjoin both signs of every row equation. -/
def withRows (S : Rules ι) : List (ι → ℤ) → Rules ι
  | [] => S
  | u::us => face (withRows S us) u 0
/-- One homogeneous equation preserves all positive stages and closures. -/
theorem compress_closures (hs : Small S) (hb : BoxAt S 0 lo hi)
    (u : ι → ℤ) (xs : List (ι → ℤ)) :
    ∃ w, ∀ n : ℕ, 1 ≤ n →
      stage (withRows S (u::xs)) n = stage (face S w 0) n ∧
      cgClosure^[n] (realFeasible (withRows S (u::xs))) =
      cgClosure^[n] (realFeasible (face S w 0)) := by sorry
end Merge

namespace Overhead
/-- The three pair sums of the first three coordinates. -/
def row : Fin 3 → Fin 6 → ℤ :=
  ![unitV 0 + unitV 1, unitV 0 + unitV 2, unitV 1 + unitV 2]
/-- Locations recording the scaled pair sums. -/
def tail : Fin 3 → Fin 6 := ![3,4,5]
/-- One of the three encoding equations. -/
def offer (i : Fin 3) : Fin 6 → ℤ := unitV (tail i) - (4 : ℤ) • row i
/-- The three equations in the box of height three. -/
def S : Rules (Fin 6) := premises 3 offer (fun _ => (0 : ℚ)) 0
/-- A six-coordinate body collapses in one round while one bound needs depth two. -/
theorem semantic_gap :
    IsLeast {k : ℕ | cgClosure^[k] (realFeasible S) = {0}} 1 ∧
    IsLeast {k : ℕ | DerAt S k (unitV 0) 0} 2 := by sorry
end Overhead

/-! ## Universal prices and exact certificates -/
section
variable {ι κ K : Type} [Fintype ι] [Field K]
  {B : ℤ} {F : κ → ι → ℤ} {c : κ → ℝ} {C : ℝ} {T : ι → K}
variable [DecidableEq ι] [CharZero K]
/-- A combination of at most d integral directions with finite proofs. -/
def Certificate (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) (C : ℝ) (T : ι → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (M : J → ι → ℤ) (a : J → K),
    Fintype.card J ≤ Fintype.card ι ∧ (∀ i, T i = ∑ j, a j * (M j i : K)) ∧
    ∀ j, Der (premises B F c C) (M j) 0
variable {α β : Type} [Fintype α] [Fintype β] [Fintype κ]
  {D : κ → Matrix α β ℤ} {H : ℝ} {U : Matrix α β K}
/-- The field-valued matrix as a vector of entries. -/
def entries (U : Matrix α β K) : α × β → K := fun i => U i.1 i.2
variable [DecidableEq α] [DecidableEq β]
/-- A characteristic-zero target recovers exactly when it has a finite certificate. -/
theorem near_matrix_certificate :
    NearMatrix H (offered D c C) U ↔ Certificate ⌊H⌋ (flat ∘ D) c C (entries U) := by sorry

/-- A least price admits an upper certificate and one test rejecting all cheaper offers. -/
theorem least_matrix_certificate :
    IsLeast {p | ∃ G : Finset (Matrix α β ℤ), G ⊆ offered D c p ∧ NearMatrix H G U} C ↔
    Certificate ⌊H⌋ (flat ∘ D) c C (entries U) ∧
      ∃ L, BddMatrix H L ∧ matrixPair L U ≠ 0 ∧ ∀ k, c k < C → matrixPair L (D k) = 0 := by sorry
end
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- Even a panel valid only for rational targets needs at least the dimension in tests. -/
theorem panel_lower_bound {B : ℤ} (hB : 1 ≤ B) (F : κ → ι → ℤ) (c : κ → ℝ)
    (L : Finset (ι → ℤ))
    (h : ∀ (T : ι → ℚ) (C : ℝ), Recovers B F c C T ↔
      ∀ l ∈ L, evalK l T ≠ 0 → ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0) :
    Fintype.card ι ≤ L.card := by sorry

/-- A single independent panel attains that minimum over every characteristic-zero field. -/
theorem simultaneous_tests_sharp {B : ℤ} (hB : 1 ≤ B) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L : Finset (ι → ℤ), L.card = Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)) ∧ (∀ l ∈ L, Height (B : ℚ) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (T : ι → K) (C : ℝ),
        Recovers B F c C T ↔ ∀ l ∈ L, evalK l T ≠ 0 → ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0 := by sorry

/-- An undetected test has price infinity, including for an empty dictionary. -/
def hitPrice (F : κ → ι → ℤ) (c : κ → ℝ) (l : ι → ℤ) : WithTop ℝ :=
  (Finset.univ.filter fun k => pairZ l (F k) ≠ 0).inf fun k => (c k : WithTop ℝ)
end
section
variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K]
/-- Extended real prices including both infinities. -/
abbrev PriceLine := WithBot (WithTop ℝ)
/-- A finite real cap on the extended price line. -/
def quote (C : ℝ) : PriceLine := ↑(C : WithTop ℝ)
/-- Maximum label of any panel member detecting the target. -/
def panelPrice (L : Finset (ι → ℤ)) (F : κ → ι → ℤ) (c : κ → ℝ) (T : ι → K) :
    PriceLine := by
  classical
  exact L.sup fun l => if evalK l T ≠ 0 then (↑(hitPrice F c l) : PriceLine) else ⊥
end
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
/-- Each bounded row is paired with an integral direction. Only finite labels
require a derivation, at most one per row across the entire price range. -/
structure Paired (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ)
    (L : Finset (ι → ℤ)) (G : (ι → ℤ) → ι → ℤ) : Prop where
  size : L.card = Fintype.card ι
  bounded : ∀ l ∈ L, Height (B : ℚ) l
  diagonal : ∀ l ∈ L, ∀ v ∈ L, pairZ v (G l) ≠ 0 ↔ v = l
  proofs : ∀ l ∈ L, hitPrice F c l = ⊤ ∨
    ∃ p : ℝ, hitPrice F c l = ↑p ∧ Der (premises B F c p) (G l) 0
end
section
variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  [DecidableEq α] [DecidableEq β] {D : κ → Matrix α β ℤ} {c : κ → ℝ}
  {H : ℝ} {L : Finset (α × β → ℤ)} {G : (α × β → ℤ) → α × β → ℤ}
/-- One bounded panel prices all matrix targets and presents all recoverable spaces. -/
theorem universal_matrix_price (hH : 1 ≤ H) (D : κ → Matrix α β ℤ) (c : κ → ℝ) :
    ∃ L G, Paired ⌊H⌋ (flat ∘ D) c L G ∧
      ∀ (K : Type) [Field K] [CharZero K] (U : Matrix α β K) (C : ℝ),
        (NearMatrix H (offered D c C) U ↔
          panelPrice L (flat ∘ D) c (entries U) ≤ quote C) ∧
        (NearMatrix H (offered D c C) U ↔ entries U ∈
          generated K (G '' {l | l ∈ L ∧ hitPrice (flat ∘ D) c l ≤ ↑C})) := by sorry
end
section
variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
/-- One subset of original offers works for every height and every cap. -/
theorem sparse_offers (D : κ → Matrix α β ℤ) (c : κ → ℝ) :
    ∃ W : Finset (Matrix α β ℤ), W.card ≤ Fintype.card (α × β) ∧
      (∀ f ∈ W, ∃ k, D k = f) ∧
      ∀ (K : Type) [CommRing K] (U : Matrix α β K) (H C : ℝ),
        NearMatrix H (offered D c C) U ↔ NearMatrix H (W ∩ offered D c C) U := by sorry
end

/-! ## Symmetric quotient bounds and conditional proof depth -/
section
variable {J ι : Type} [Fintype J]
variable {K : Set (ι → ℝ)}
/-- Real span of the integral points of K. -/
def intSpan (K : Set (ι → ℝ)) : Submodule ℝ (ι → ℝ) :=
  generated ℝ {w | integral ℝ w ∈ K}
variable [Fintype ι]
/-- Quotient exclusion for every origin-symmetric convex set containing zero. -/
theorem quotient_squeeze_rank (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hneg : ∀ v ∈ K, -v ∈ K) {x : ι → ℝ} {z : ι → ℤ}
    (hx : ((Module.finrank ℝ (intSpan K) : ℝ) + 1) ^
      (Module.finrank ℝ (intSpan K) + 1) • x ∈ K)
    (hV : x - integral ℝ z ∈ intSpan K) : integral ℝ z ∈ intSpan K := by sorry
end
section
variable {ι J : Type} [Fintype ι] [Fintype J] {B : ℝ} {K : Set (ι → ℝ)}
/-- The body is a central section of its coordinate box. -/
def IsSlice (K : Set (ι → ℝ)) (B : ℝ) : Prop :=
  ∀ x, x ∈ K ↔ x ∈ Submodule.span ℝ K ∧ ∀ i, |x i| ≤ B
/-- The number of codes in the box-specific counting argument. -/
def capacity (d r : ℕ) : ℕ := (8 * (r.sqrt + 1)) ^ d
/-- An independent energy estimate exploits the enclosing coordinate box. -/
theorem box_squeeze (hB : 0 < B) (hk : IsSlice K B)
    {x : ι → ℝ} {z : ι → ℤ}
    (hx : (2 * (capacity (Fintype.card ι) (Module.finrank ℝ (intSpan K)) : ℝ)) • x ∈ K)
    (hV : x - integral ℝ z ∈ intSpan K) : integral ℝ z ∈ intSpan K := by sorry
end
section
variable {ι : Type}
/-- Direction space of the affine hull, also defined for empty sets. -/
def diffSpan (K : Set (ι → ℝ)) :=
  Submodule.span ℝ {v | ∃ x ∈ K, ∃ y ∈ K, x - y = v}
/-- Affine dimension measured on the difference space. -/
def diffDim (K : Set (ι → ℝ)) := Module.finrank ℝ (diffSpan K)
variable [Fintype ι] {K J : Set (ι → ℝ)} {f : ι → ℤ} {S : Rules ι}
/-- Open unit slab avoiding every integral level of some integral form. -/
def BetweenLevels (K : Set (ι → ℝ)) : Prop :=
  ∃ (f : ι → ℤ) (b : ℤ), ∀ x ∈ K, (b : ℝ) < evalK f x ∧ evalK f x < (b : ℝ) + 1
/-- Nonconstant integer form of strict width below twice the affine dimension. -/
def NarrowForm (K : Set (ι → ℝ)) : Prop :=
  ∃ f : ι → ℤ, (∃ x ∈ K, ∃ y ∈ K, evalK f x ≠ evalK f y) ∧
    ∀ x ∈ K, ∀ y ∈ K, evalK f x - evalK f y < 2 * (diffDim K : ℝ)
/-- Geometric hypothesis only. Width is required for positive-dimensional,
compact, convex, integer-free sets outside the trivial slab case. -/
def EmptyFlat (ι : Type) [Fintype ι] : Prop :=
  ∀ K : Set (ι → ℝ), K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ l : ι → ℤ, integral ℝ l ∉ K) → 0 < diffDim K →
    BetweenLevels K ∨ NarrowForm K
end
/-- Refutation budget from integer level widths in each remaining dimension.
At dimension zero one round permits exclusion of a fractional singleton. -/
def flatDepth (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + ((W (d+1) + 2)/2) * (flatDepth W d + 1)
/-- Upper bound on levels removed in each direction. -/
def layerCount (d k : ℕ) := 3 * k * (d + 1)
/-- Budget for a section of dimension m in d coordinates. -/
def rounds (d k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (1 + layerCount d k * (6 * m.factorial)) + rounds d k m
/-- Smaller of the two proven exclusion scales. -/
def adaptiveScale (d r : ℕ) := min (2 * capacity d r) ((r+1)^(r+1))
/-- Uniform dimension-only choice of the depth budget. -/
def depthBudget (d : ℕ) := rounds d (2 * capacity d d) d
/-- A closed expression for the face-removal budget. -/
theorem rounds_closed (d k m : ℕ) :
    rounds d k m = 1 + m + (layerCount d k * 6) * ∑ j ∈ Finset.range m, j.factorial := by sorry

/-- An explicit dimension-only bound on the square of the uniform budget. -/
theorem rank_square (d : ℕ) (hd : 1 ≤ d) :
    (rounds d (2 * capacity d d) d)^2 ≤ (37*d*(d+1))^2 * (256*d^3)^d := by sorry
section
variable {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder γ]
  {F : κ → ι → ℤ} {c : κ → γ} {C : γ} {B : ℤ} {M : ι → ℤ}
/-- Given flatness, the actual survivor rank and section dimension bound the depth. -/
theorem near_depth_adaptive_iff (geo : EmptyFlat ι) (hB : 1 ≤ B) :
    let K := realFeasible (premises B F c C)
    let d := Fintype.card ι
    Near (B : ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C)
        (rounds d (adaptiveScale d (Module.finrank ℝ (intSpan K))) (diffDim K)) M 0 := by sorry
variable {K : Type} [Field K] [CharZero K] {T : ι → K} {p : κ → ℝ} {P : ℝ}
/-- Integral coordinate certificates sharing a common upper bound on cut depth. -/
def CertificateAt (n : ℕ) (B : ℤ) (F : κ → ι → ℤ) (p : κ → ℝ) (P : ℝ) (T : ι → K) :
    Prop :=
  ∃ (J : Type) (_ : Fintype J) (M : J → ι → ℤ) (a : J → K),
    Fintype.card J ≤ Fintype.card ι ∧ (∀ i, T i = ∑ j, a j * (M j i : K)) ∧
    ∀ j, DerAt (premises B F p P) n (M j) 0
variable [Fintype κ] {L : Finset (ι → ℤ)} {G : (ι → ℤ) → ι → ℤ}
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {D : κ → Matrix α β ℤ} {H : ℝ} {U : Matrix α β K}
/-- Given flatness, finite matrix recovery is equivalent to bounded-depth certification. -/
theorem near_matrix_depth_iff (geo : EmptyFlat (α × β)) (hH : 1 ≤ H) :
    NearMatrix H (offered D p P) U ↔
      CertificateAt (depthBudget (Fintype.card (α × β))) ⌊H⌋ (flat ∘ D) p P (entries U) := by sorry

/-- Given flatness, one panel has a common depth guarantee for every finite label. -/
theorem universal_matrix_depth (geo : EmptyFlat (α × β)) (hH : 1 ≤ H)
    (D : κ → Matrix α β ℤ) (p : κ → ℝ) :
    ∃ L G, Paired ⌊H⌋ (flat ∘ D) p L G ∧
      (∀ l ∈ L, ∀ P : ℝ, hitPrice (flat ∘ D) p l ≤ ↑P ↔
        DerAt (premises ⌊H⌋ (flat ∘ D) p P)
          (depthBudget (Fintype.card (α × β))) (G l) 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (U : Matrix α β K) (P : ℝ),
        (NearMatrix H (offered D p P) U ↔
          panelPrice L (flat ∘ D) p (entries U) ≤ quote P) ∧
        (NearMatrix H (offered D p P) U ↔
          CertificateAt (depthBudget (Fintype.card (α × β))) ⌊H⌋
            (flat ∘ D) p P (entries U)) := by sorry
end

/-! ## Support conditions for persistence under rounding -/

namespace Persistence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Rules ι} {x : ι → ℝ}
  {lo hi f : ι → ℤ} {R n j : ℕ} {η a : ℝ}
/-- η may be any lower bound for the retained fraction at the final stage.
The integral alternative is signed, so only a positive support witness is needed. -/
def CriticalGap (S : Rules ι) (x : ι → ℝ) (R : ℕ) (η : ℝ) : Prop :=
  ∀ f, evalK f x = 0 ∨ (R : ℝ) ≤ η * |evalK f x| ∨
    ∃ z, Valid S z ∧ (R : ℤ) ≤ pairZ z f
/-- Contraction factor at integer support threshold R. -/
def ratio (R : ℕ) : ℝ := R / ((R : ℝ) + 1)
/-- Both contracted points persist after n closures. -/
def Alive (S : Rules ι) (x : ι → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  a • x ∈ cgClosure^[n] (realFeasible S) ∧ -(a • x) ∈ cgClosure^[n] (realFeasible S)
/-- Retained fraction after the four consecutive contraction blocks. -/
def last258 : ℝ :=
  ratio 1 ^ 409 * (ratio 2 ^ 326 * (ratio 3 ^ 298 * (ratio 4 ^ 137 * 1)))
/-- A projected multiple preserves a pair of contracted points. -/
theorem radius_survives {k : ℝ} (hk : 2 ^ (j-1) ≤ k)
    (hb : BoxAt S 0 lo hi) (hs : ∀ z, Valid S z → Valid S (-z)) {w : ι → ℤ}
    (hw : x - k • integral ℝ w ∈ intSpan (realFeasible S))
    (h : x ∈ realFeasible S) (h' : -x ∈ realFeasible S) :
    Alive S x j (1 / 2 ^ j) := by sorry

/-- Four explicit support bounds imply survival for 1,170 rounds. -/
theorem schedule_258 (hb : BoxAt S 0 lo hi) (h : x ∈ realFeasible S)
    (h' : -x ∈ realFeasible S)
    (hg4 : CriticalGap S x 4 (4/2^46))
    (hg3 : CriticalGap S x 3 (3/2^169))
    (hg2 : CriticalGap S x 2 (2/2^359))
    (hg1 : CriticalGap S x 1 (1/2^767)) :
    Alive S x 1170 last258 := by sorry

/-- Under those hypotheses a detected target requires depth at least 1,171. -/
theorem lower_258 (hb : BoxAt S 0 lo hi) (h : x ∈ realFeasible S)
    (h' : -x ∈ realFeasible S)
    (hg4 : CriticalGap S x 4 (4/2^46))
    (hg3 : CriticalGap S x 3 (3/2^169))
    (hg2 : CriticalGap S x 2 (2/2^359))
    (hg1 : CriticalGap S x 1 (1/2^767))
    (hf : evalK f x ≠ 0) (hd : DerAt S j f 0) : 1171 ≤ j := by sorry
end Persistence
end Cuts

/-! ## One four-offer pool and its direct sums -/

namespace IterationLimit
/-- First offer in the height-seven example. -/
def f₁ : Fin 6 → ℤ := ![1,0,0,0,-2,-1]
/-- Second offer. -/
def f₂ : Fin 6 → ℤ := ![0,1,0,0,1,-2]
/-- Third offer. -/
def f₃ : Fin 6 → ℤ := ![0,0,-4,0,1,0]
/-- Fourth offer. -/
def f₄ : Fin 6 → ℤ := ![0,0,0,-4,0,1]
/-- The primitive target with third entry one and fourth entry n. -/
def M (n : ℕ) : Fin 6 → ℤ := ![0,0,1,(n : ℤ),0,0]
end IterationLimit

namespace Blocks
variable {ι κ : Type}
/-- Rational subspaces may be chosen separately on each block. -/
def direct (A : κ → Submodule ℚ (ι → ℚ)) : Submodule ℚ (κ × ι → ℚ) where
  carrier := {x | ∀ j, (fun i => x (j,i)) ∈ A j}
  zero_mem' := fun j => (A j).zero_mem
  add_mem' := fun hx hy j => (A j).add_mem (hx j) (hy j)
  smul_mem' := fun a _ hx j => (A j).smul_mem a (hx j)
/-- Direct sum of identical rational spaces. -/
def blocks (κ : Type) (A : Submodule ℚ (ι → ℚ)) : Submodule ℚ (κ × ι → ℚ) :=
  direct (fun _ => A)
/-- Repeat the target across every block. -/
def repeated (κ : Type) {R : Type} (x : ι → R) : κ × ι → R := fun ji => x ji.2
/-- The third coordinate vector in a single block. -/
def gapTarget : Fin 6 → ℤ := ![0,0,1,0,0,0]
end Blocks

namespace Cuts.Rank
open Nightfall.GLN.Price.IterationLimit
/-- The four displayed offers indexed by Fin 4. -/
def offers : Fin 4 → Fin 6 → ℤ := ![f₁,f₂,f₃,f₄]
/-- Every offer in this example costs zero. -/
def price : Fin 4 → ℚ := fun _ => 0
/-- At height seven each target outside the pool needs exactly two rounds.
The full residual product is at least 21/20 for every finite set of primes. -/
theorem pool_separation {f : Fin 6 → ℤ} (hout : liftZ f ∉ Pool offers price 0) :
    Exact 7 offers price f 0 ∧
    IsLeast {n : ℕ | DerAt (premises 7 offers price 0) n f 0} 2 ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∀ v ∈ Products 7 S (Pool offers price 0) f, 21/20 ≤ v := by sorry

/-- A primitive family separates recovery from the best product by arbitrarily much. -/
theorem pool_unbounded (T : ℚ) :
    ∃ n : ℕ, 1 ≤ n ∧ Primitive (M n) ∧ Near 7 (Pool offers price 0) (M n) ∧
      T < 7 * (3 * (n : ℚ) + 1) / 20 ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        IsLeast (Products 7 S (Pool offers price 0) (M n)) (7 * (3 * (n : ℚ) + 1) / 20) := by sorry
open Blocks
/-- Repeating the third unit target in k blocks gives the exact optimum 21k/20. -/
theorem pool_repeat {S : Finset ℕ} (k : ℕ) (hk : 0 < k) (hS : ∀ p ∈ S, Nat.Prime p) :
    liftZ (repeated (Fin k) gapTarget) ∉ blocks (Fin k) (Pool offers price 0) ∧
    Near 7 (blocks (Fin k) (Pool offers price 0)) (repeated (Fin k) gapTarget) ∧
    IsLeast (Products 7 S (blocks (Fin k) (Pool offers price 0)) (repeated (Fin k) gapTarget))
      (21 * (k : ℚ) / 20) := by sorry
end Cuts.Rank
end Price
end Nightfall.GLN
end
