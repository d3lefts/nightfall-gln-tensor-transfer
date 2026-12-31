import ArithmeticAdapter
import SplitArithmetic

open scoped BigOperators
namespace Nightfall.GLN
open Finset Fintype Real Kronecker
open AddMonoidAlgebra (single)
noncomputable section

/-- Arithmetic refinement of GLN's split expansion: each individual local
coefficient matrix has an integral coordinate model of height m. -/
def HasArithmeticSplitExpansion {K α β : Type} [Field K] [CharZero K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s m : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp t ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp s ∧ (∀ f ∈ F, 𝒩 (e i - r) f) ∧ HasArithmeticCoordinates m (S i)

theorem HasArithmeticSplitExpansion.mono_cutoff
    {K α β : Type} [Field K] [CharZero K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H H' t s m : ℝ} {𝒩 : ℝ → Matrix α β ℤ → Prop}
    {T : Matrix α β (Pol K)} (h : HasArithmeticSplitExpansion v κ H t s m 𝒩 T) (hH : H' ≤ H) :
    HasArithmeticSplitExpansion v κ H' t s m 𝒩 T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI, hT, fun i => ?_⟩
  obtain ⟨r,F,h1,h2,h3,h4,h5⟩ := h i
  exact ⟨r,F,h1,fun ℓ hℓ ha => h2 ℓ (fun a b => (hℓ a b).trans (Real.exp_le_exp.mpr hH)) ha,h3,h4,h5⟩

theorem HasArithmeticSplitExpansion.kronecker3
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H t t' s s' : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasArithmeticSplitExpansion v κ (3 * H) t s (exp H) 𝒩 T →
    HasSplitExpansion v κ (3 * H) t' s' 𝒩' T' →
    1 ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩' y f → BddMatrix (exp H) f) →
    HasSplitExpansion v κ H (t + t') (s + s')
      (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by
  classical
  rintro ⟨I, _, e, S, hI, hT, h⟩ ⟨I', _, e', S', hI', hT', h'⟩ hH c c' b'
  refine ⟨I × I', inferInstance, fun i => e i.1 + e' i.2, fun i => S i.1 ⊗ₖ S' i.2, ?_,
    fun a b => ?_, fun i => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]; gcongr
  · simp [hT, hT', Finset.sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨r,F,h1,h2,h3,h4,h5⟩ := h i.1
  obtain ⟨r',F',g1,g2,g3,g4⟩ := h' i.2
  have h2' : NearMatrix ((exp H)^3) F (S i.1) := by
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using h2
  have g2' : NearMatrix ((exp H)^3) F' (S' i.2) := by
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using g2
  refine ⟨r+r',.image₂ (· ⊗ₖ ·) F F',fun _ _ => (h1 _ _).mul (g1 _ _),
    near_kronecker_arithmetic3 (by linarith [Real.add_one_le_exp H]) c c'
      (fun f hf => b' _ _ (g4 f hf)) (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h5 h2' g2',?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_,_,_,_,h4 f hf,g4 f' hf',by ring,rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul,Real.exp_add]; gcongr

theorem arithmetic_split_tensor_product_formula3
    {K α β α' β' P : Type} [Field K] [CharZero K] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β'] [Fintype P]
    {V : P → AbsoluteValue K ℝ} {O : Subring K}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}
    {κ H c X e : ℝ} {A B t t' s s' x y : P → ℝ}
    {N : ℝ → Matrix α β ℤ → Prop} {N' : ℝ → Matrix α' β' ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    (hO : ∀ a ∈ O, a ≠ 0 → 1 ≤ ∏ p, V p a)
    (h : ∀ p, HasArithmeticSplitExpansion (V p) κ (A p) (t p) (s p) (exp H) (fun z => N (x p + z)) T)
    (h' : ∀ p, HasSplitExpansion (V p) κ (B p) (t' p) (s' p) (fun z => N' (y p + z)) T')
    (hA : ∀ p, 3*H ≤ A p) (hB : ∀ p, 3*H ≤ B p)
    (hκ : 0 ≤ κ) (hH : 1 ≤ H)
    (hc₁ : card (α × β) ≤ exp H) (hc₂ : card (α' × β') ≤ exp H)
    (hc : card ((α × α') × (β × β')) ≤ exp c)
    (hb' : ∀ a f, N' a f → BddMatrix (exp H) f)
    (hX : ∑ p, (x p + y p - X + κ * (H + c + (t p + t' p))) < 0)
    (hT : ∀ i j, ((T ⊗ₖ T') i j).coeff e ∈ O) :
    ∃ F, NearMatrix (exp H) F ((T ⊗ₖ T').map (·.coeff e)) ∧
      (F.card : ℝ) ≤ ∑ p, exp (t p + t' p) * exp (s p + s' p) ∧
      ∀ f ∈ F, TensorCost N N' (X + e) f := by
  have localExpansion (p : P) : HasSplitExpansion (V p) κ H (t p + t' p) (s p + s' p)
      (fun z => TensorCost N N' (x p + y p + z)) (T ⊗ₖ T') := by
    apply (HasArithmeticSplitExpansion.kronecker3
      ((h p).mono_cutoff (hA p)) ((h' p).mono_cutoff (hB p)) hH hc₁ hc₂
      (fun _ _ h => hb' _ _ h)).mono_pred
    intro z g hg
    obtain ⟨a,b,f,f',ha,hb,heq,hg⟩ := hg
    exact ⟨x p+a,y p+b,f,f',ha,hb,by linarith,hg⟩
  exact HasSplitExpansion.product_formula (N := TensorCost N N')
    (fun {a b f} hab hf => TensorCost.mono (N := N) (N' := N') (@hN) hab hf) hO localExpansion hκ hc hX e hT

#print axioms HasArithmeticSplitExpansion.kronecker3
#print axioms arithmetic_split_tensor_product_formula3
end
end Nightfall.GLN
