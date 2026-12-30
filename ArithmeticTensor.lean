module

public import ArithmeticRecovery

@[expose] public section


noncomputable section
namespace Nightfall.GLN
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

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
      (T ⊗ₖ T') := by
  classical
  rintro ⟨I, _, e, S, hI, hT, h⟩ ⟨I', _, e', S', hI', hT', h'⟩ hH hd hd' c c' b b'
  refine ⟨I × I', inferInstance, fun i => e i.1 + e' i.2, fun i => S i.1 ⊗ₖ S' i.2, ?_,
    fun a b => ?_, fun i => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]; gcongr
  · simp [hT, hT', Finset.sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1
  obtain ⟨r', F', g1, g2, g3, g4⟩ := h' i.2
  have h2' : NearMatrix ((exp H)^4) F (S i.1) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using h2
  have g2' : NearMatrix ((exp H)^10) F' (S' i.2) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using g2
  refine ⟨r + r', .image₂ (· ⊗ₖ ·) F F', fun _ _ => (h1 _ _).mul (g1 _ _),
    near_kronecker_asymmetric (by linarith [Real.add_one_le_exp H]) c c'
      (h3.trans (by gcongr)) (g3.trans (by gcongr))
      (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
      (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2' g2', ?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_, _, _, _, h4 f hf, g4 f' hf', by ring, rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul, Real.exp_add]; gcongr

/-- Predicate for the tensor dictionary with additive cost. -/
def TensorCost {α β α' β' : Type}
    (N : ℝ → Matrix α β ℤ → Prop) (N' : ℝ → Matrix α' β' ℤ → Prop)
    (z : ℝ) (g : Matrix (α × α') (β × β') ℤ) : Prop :=
  ∃ a b f f', N a f ∧ N' b f' ∧ z = a + b ∧ g = f ⊗ₖ f'

lemma TensorCost.mono {α β α' β' : Type}
    {N : ℝ → Matrix α β ℤ → Prop} {N' : ℝ → Matrix α' β' ℤ → Prop}
    (hN : ∀ {a b f}, a ≤ b → N a f → N b f)
    {a b : ℝ} {g : Matrix (α × α') (β × β') ℤ}
    (hab : a ≤ b) (h : TensorCost N N' a g) : TensorCost N N' b g := by
  obtain ⟨y, y', f, f', hy, hy', heq, hg⟩ := h
  exact ⟨y + (b-a), y', f, f', hN (by linarith) hy, hy', by linarith, hg⟩

theorem HasBoundedExpansion.mono_pred
    {K α β : Type} [Field K] [Fintype α] [Fintype β]
    {v : AbsoluteValue K ℝ} {κ H d : ℝ}
    {N N' : ℝ → Matrix α β ℤ → Prop} {T : Matrix α β (Pol K)}
    (h : HasBoundedExpansion v κ H d N T)
    (hN : ∀ a f, N a f → N' a f) : HasBoundedExpansion v κ H d N' T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI, hT, fun i => ?_⟩
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  exact ⟨r, F, h1, h2, h3, fun f hf => hN _ _ (h4 f hf)⟩

/-- Arithmetic coefficient transference at a finite, explicit log height H,
with unequal cutoff budgets and place-wise term counts. -/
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
      ∀ f ∈ F, TensorCost N N' (X + e) f := by
  have localExpansion (p : P) : HasBoundedExpansion (V p) κ H (d p + d' p)
      (fun z => TensorCost N N' (x p + y p + z)) (T ⊗ₖ T') := by
    apply (HasBoundedExpansion.kronecker_unequal
      ((h p).mono_cutoff (hA p)) ((h' p).mono_cutoff (hB p)) hH (hd p) (hd' p) hc₁ hc₂
      (fun _ _ h => hb _ _ h) (fun _ _ h => hb' _ _ h)).mono_pred
    intro z g hg
    obtain ⟨a, b, f, f', ha, hb, heq, hg⟩ := hg
    exact ⟨x p + a, y p + b, f, f', ha, hb, by linarith, hg⟩
  exact HasBoundedExpansion.product_formula (N := TensorCost N N')
    (fun {a b f} hab hf => TensorCost.mono (N := N) (N' := N') (@hN) hab hf) hO localExpansion hκ hc hX e hT

#print axioms Nightfall.GLN.HasBoundedExpansion.kronecker_unequal
#print axioms Nightfall.GLN.tensor_product_formula
end Nightfall.GLN
