module
public import ResidualMass
public import Mathlib.Data.NNReal.Basic
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Finset
open scoped BigOperators NNReal
variable {J : Type} [Fintype J] [DecidableEq J]

def affordable (cost : J → ℝ) (X : ℝ) : Finset J :=
  univ.filter fun i => cost i ≤ X

def residualWeight (arch : Bool) (weight : J → ℝ≥0) (selected : Finset J) : ℝ≥0 :=
  if arch then ∑ i ∈ univ \ selected, weight i else (univ \ selected).sup weight

lemma residualWeight_antitone (arch : Bool) (w : J → ℝ≥0) {s t : Finset J}
    (hst : s ⊆ t) : residualWeight arch w t ≤ residualWeight arch w s := by
  classical
  have hh : univ \ t ⊆ (univ \ s : Finset J) := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,fun hs => (mem_sdiff.mp hi).2 (hst hs)⟩
  cases arch
  · simp only [residualWeight,Bool.false_eq_true,ite_false]
    exact Finset.sup_mono hh
  · simp only [residualWeight,ite_true]
    exact Finset.sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => bot_le

lemma affordable_optimal (arch : Bool) (w : J → ℝ≥0) (cost : J → ℝ) (X : ℝ)
    (s : Finset J) (h : ∀ i ∈ s, cost i ≤ X) :
    residualWeight arch w (affordable cost X) ≤ residualWeight arch w s := by
  apply residualWeight_antitone
  intro i hi
  simp [affordable,h i hi]

lemma affordable_mono (cost : J → ℝ) {X Y : ℝ} (h : X ≤ Y) :
    affordable cost X ⊆ affordable cost Y := by
  intro i hi
  have h1 : cost i ≤ X := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,h1.trans h⟩

variable {K α β P : Type} [Field K] [Fintype α] [Fintype β] [Fintype P] [DecidableEq P]
variable {I : P → Type} [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]

/-- At a fixed price threshold, all affordable summands minimize the
nonnegative local residual upper bounds simultaneously. This optimizes the
stated sufficient mass criterion, not the true minimum dictionary price. -/
theorem affordable_global_optimal
    (arch : Finset P) (w : ∀ p, I p → ℝ≥0) (cost : ∀ p, I p → ℝ)
    (X : ℝ) (selected : ∀ p, Finset (I p))
    (h : ∀ p i, i ∈ selected p → cost p i ≤ X) :
    (∏ p, residualWeight (decide (p ∈ arch)) (w p) (affordable (cost p) X)) ≤
    ∏ p, residualWeight (decide (p ∈ arch)) (w p) (selected p) := by
  exact Finset.prod_le_prod' fun p _ => affordable_optimal _ _ _ _ _ (h p)

/-- Cost-feasible certificate with actual residual masses: no uniform
expansion counts, no global entry budget, no duplicate-exponent hypothesis.
The per-place numerical weights can be upper bounds roundable by interval
arithmetic. -/
theorem affordable_residual_certificate
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {M : Matrix α β K} {B X : ℝ} {N : ℝ → Matrix α β ℤ → Prop}
    (hB : 0 ≤ B)
    (arch : Finset P) (hu : ∀ p ∉ arch, IsUltra (V p))
    (S : ∀ p, I p → Matrix α β K) (F : ∀ p, I p → Finset (Matrix α β ℤ))
    (cost : ∀ p, I p → ℝ) (w : ∀ p, I p → ℝ≥0)
    (hM : ∀ p, M = ∑ i, S p i) (hOM : ∀ a b, M a b ∈ O)
    (hO : ∀ z ∈ O, z ≠ 0 → 1 ≤ ∏ p, V p z)
    (hNear : ∀ p i, NearMatrix B (F p i) (S p i))
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hCost : ∀ p i f, f ∈ F p i → N (cost p i) f)
    (hArch : ∀ p ∈ arch, ∀ i, B*(∑ a,∑ b,V p (S p i a b)) ≤ (w p i:ℝ))
    (hUltra : ∀ p ∉ arch, ∀ i a b, V p (S p i a b) ≤ (w p i:ℝ))
    (hStrict : (∏ p, residualWeight (decide (p∈arch)) (w p) (affordable (cost p) X)) < 1) :
    ∃ D : Finset (Matrix α β ℤ), NearMatrix B D M ∧
      D.card ≤ ∑ p, ∑ i ∈ affordable (cost p) X, (F p i).card ∧ ∀ f ∈ D, N X f := by
  let selected := fun p => affordable (cost p) X
  let mass : P → ℝ := fun p => residualWeight (decide (p∈arch)) (w p) (selected p)
  apply residual_mass_certificate (I:=I) arch hu S F selected mass hM hOM hO (fun p i _ => hNear p i) ?_ ?_ ?_ ?_ ?_
  · intro p i hi f hf
    exact hN ((mem_filter.mp hi).2) (hCost p i f hf)
  · intro p
    dsimp [mass]
    positivity
  · intro p hp
    dsimp [mass,residualWeight]
    simp only [hp,decide_true,ite_true,NNReal.coe_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hArch p hp i
  · intro p hp i hi a b
    dsimp [mass,residualWeight]
    simp only [hp,decide_false,Bool.false_eq_true,ite_false]
    exact (hUltra p hp i a b).trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f:=w p) (mem_sdiff.mpr ⟨mem_univ _,hi⟩)))
  · change ∏ p, ((residualWeight (decide (p∈arch)) (w p) (selected p)):ℝ) < 1
    exact_mod_cast hStrict

#print axioms affordable_global_optimal
#print axioms affordable_residual_certificate
end Nightfall.GLN
