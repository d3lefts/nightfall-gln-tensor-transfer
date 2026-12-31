import MultiArithmetic
open Finset
open scoped BigOperators NNReal
namespace Nightfall.GLN.Robust
variable {ι J τ K P : Type} [Fintype ι] [Fintype J] [Fintype τ] [Field K] [CharZero K]
variable [DecidableEq ι] [DecidableEq J] [Fintype P] [DecidableEq P]
variable {I : P → Type} [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]

/-- A tensor as an actual GLN column matrix, with its materialized tuple offers. -/
def multiTargetMatrix {n : ℕ} (T : Fin (n+1) → ι → K) : Matrix (Fin (n+1) → ι) Unit K :=
  fun p _ => ∏ j,T j (p j)

def multiMaterial {n : ℕ} (F : Fin (n+1) → J → ι → ℤ) (f : Fin (n+1) → J) : Matrix (Fin (n+1) → ι) Unit ℤ :=
  fun p _ => ∏ j,F j (f j) (p j)

theorem multi_tensor_matrix_survival (n : ℕ)
    (T : Fin (n+1) → ι → K) (F : Fin (n+1) → J → ι → ℤ) (q : Fin (n+1) → ℕ)
    (m : ℝ) (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (hF : ∀ j f, Bounded m (F j f))
    (a : Fin n → τ → K) (t : Fin n → τ → ι → ℤ)
    (ha : ∀ j, LinearIndependent ℚ (a j)) (ht : ∀ j k, Bounded m (t j k))
    (hcoord : ∀ j : Fin n, ∀ i, T j.castSucc i = ∑ k,a j k*(t j k i : K))
    (hRob : ∀ j, TagRobust (m^(2*n+1)) (q j) (F j) (T j)) :
    MatrixSurvival m (∏ j,q j) (univ : Finset (Fin (n+1) → J)) (multiMaterial F) (multiTargetMatrix T) := by
  classical
  intro E hE L hL hAnn
  let l : (Fin (n+1) → ι) → ℤ := fun p => L p ()
  have hh := multi_arithmetic_erasure_linear_cutoff n T F q m hm hI hF a t ha ht hcoord hRob E hE l (fun p => hL p ())
  have hkill : ∀ f ∈ ((univ \ E).image (fun (f : Fin (n+1) → J) (p : Fin (n+1) → ι) => ∏ j,F j (f j) (p j))),
      ∑ p, l p*f p = 0 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    have hzero := hAnn (multiMaterial F g) (mem_image_of_mem _ hg)
    simpa [matrixPair,multiMaterial,l] using hzero
  simpa [matrixPair,multiTargetMatrix,l] using hh hkill

/-- Actual multi-place product-formula recovery for arbitrary tensor depth.
Each affordable local summand is an n+1-fold tensor. All but its last target
have arithmetic coordinate models. The local demand is the product of the
individual demands, and the global erasure budget is allocated over local terms.
No recursive binary exponent is introduced. -/
theorem multi_arithmetic_knapsack_product_formula (n : ℕ)
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {M : Matrix (Fin (n+1) → ι) Unit K} {m X : ℝ} {N : ℝ → Matrix (Fin (n+1) → ι) Unit ℤ → Prop}
    (hm : 0 ≤ m) (hI : (Fintype.card ι : ℝ) ≤ m)
    (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (T : ∀ p, I p → Fin (n+1) → ι → K) (F : ∀ p, I p → Fin (n+1) → J → ι → ℤ)
    (q : ∀ p, I p → Fin (n+1) → ℕ)
    (a : ∀ p, I p → Fin n → τ → K) (t : ∀ p, I p → Fin n → τ → ι → ℤ)
    (hF : ∀ p i j f, Bounded m (F p i j f))
    (ha : ∀ p i j, LinearIndependent ℚ (a p i j)) (ht : ∀ p i j k, Bounded m (t p i j k))
    (hcoord : ∀ p i (j : Fin n) r, T p i j.castSucc r = ∑ k,a p i j k*(t p i j k r : K))
    (hRob : ∀ p i j, TagRobust (m^(2*n+1)) (q p i j) (F p i j) (T p i j))
    (cost : ∀ p, I p → ℝ) (w : ∀ p, I p → ℝ≥0) (budget : ℕ)
    (hM : ∀ p, M = ∑ i, multiTargetMatrix (T p i)) (hOM : ∀ r c, M r c ∈ O)
    (hO : ∀ z ∈ O, z ≠ 0 → 1 ≤ ∏ p,V p z)
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hCost : ∀ p i f, N (cost p i) (multiMaterial (F p i) f))
    (hArch : ∀ p ∈ arch, ∀ i, m*(∑ r,∑ c,V p (multiTargetMatrix (T p i) r c)) ≤ (w p i : ℝ))
    (hUltra : ∀ p ∉ arch, ∀ i r c, V p (multiTargetMatrix (T p i) r c) ≤ (w p i : ℝ))
    (hStrict : ∀ failed : ∀ p, Finset (I p),
      (∀ p, failed p ⊆ affordable (cost p) X) →
      (∑ p, ∑ i ∈ failed p, ∏ j, q p i j) ≤ budget →
      (∏ p, residualWeight (decide (p∈arch)) (w p) (affordable (cost p) X \ failed p)) < 1)
    (E : ∀ p, I p → Finset (Fin (n+1) → J)) (hE : (∑ p, ∑ i, (E p i).card) ≤ budget) :
    ∃ D : Finset (Matrix (Fin (n+1) → ι) Unit ℤ), NearMatrix m D M ∧
      D.card ≤ ∑ p, ∑ i ∈ affordable (cost p) X, ((univ : Finset (Fin (n+1) → J)) \ E p i).card ∧
      (∀ f ∈ D, N X f) ∧
      D ⊆ (univ.biUnion fun p => (affordable (cost p) X).biUnion fun i => ((univ \ E p i).image (multiMaterial (F p i)))) := by
  exact knapsack_resilient_product_formula hm arch hu (fun p i => multiTargetMatrix (T p i))
    (fun p i => univ) (fun p i => multiMaterial (F p i)) cost w (fun p i => ∏ j,q p i j) budget hM hOM hO
    (fun p i => multi_tensor_matrix_survival n (T p i) (F p i) (q p i) m hm hI (hF p i) (a p i) (t p i) (ha p i) (ht p i) (hcoord p i) (hRob p i))
    (@hN) (fun p i f _ => hCost p i f) hArch hUltra hStrict E hE

#print axioms multi_tensor_matrix_survival
#print axioms multi_arithmetic_knapsack_product_formula
end Nightfall.GLN.Robust
