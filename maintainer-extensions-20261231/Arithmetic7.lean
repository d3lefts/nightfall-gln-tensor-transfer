module
public import Transfer7
public import SplitArithmetic
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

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
      (T ⊗ₖ T') := by
  classical
  rintro ⟨I, _, e, S, hI, hT, h⟩ ⟨I', _, e', S', hI', hT', h'⟩ hH c c' b b'
  refine ⟨I × I', inferInstance, fun i => e i.1 + e' i.2, fun i => S i.1 ⊗ₖ S' i.2, ?_,
    fun a b => ?_, fun i => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]; gcongr
  · simp [hT, hT', Finset.sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1
  obtain ⟨r', F', g1, g2, g3, g4⟩ := h' i.2
  have h2' : NearMatrix ((exp H)^4) F (S i.1) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using h2
  have g2' : NearMatrix ((exp H)^7) F' (S' i.2) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using g2
  refine ⟨r + r', .image₂ (· ⊗ₖ ·) F F', fun _ _ => (h1 _ _).mul (g1 _ _),
    near_kronecker_asymmetric_cardinality_free7 (by linarith [Real.add_one_le_exp H]) c c'
      (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
      (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2' g2', ?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_, _, _, _, h4 f hf, g4 f' hf', by ring, rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul, Real.exp_add]; gcongr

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
      ∀ f ∈ F, TensorCost N N' (X + e) f := by
  have localExpansion (p : P) : HasSplitExpansion (V p) κ H (t p + t' p) (s p + s' p)
      (fun z => TensorCost N N' (x p + y p + z)) (T ⊗ₖ T') := by
    apply (HasSplitExpansion.kronecker_cardinality_free7
      ((h p).mono_cutoff (hA p)) ((h' p).mono_cutoff (hB p)) hH hc₁ hc₂
      (fun _ _ h => hb _ _ h) (fun _ _ h => hb' _ _ h)).mono_pred
    intro z g hg
    obtain ⟨a, b, f, f', ha, hb, heq, hg⟩ := hg
    exact ⟨x p + a, y p + b, f, f', ha, hb, by linarith, hg⟩
  exact HasSplitExpansion.product_formula (N := TensorCost N N')
    (fun {a b f} hab hf => TensorCost.mono (N := N) (N' := N') (@hN) hab hf) hO localExpansion hκ hc hX e hT
theorem near_kronecker_7 :
    ∃ C : ℕ, C = 7 ∧ ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^C) F T → NearMatrix (m^C) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by
  refine ⟨7, rfl, ?_⟩
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 bF bF' hG hT hT'
  have hpow : m^4 ≤ m^7 := by
    rw [show (7:ℕ)=4+3 by decide,pow_add]
    have hm3 : 1 ≤ m^3 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) hm3
  apply near_kronecker_asymmetric_cardinality_free7 hm h1 h2 bF bF' hG _ hT'
  intro L hL hAnn
  exact hT L (fun i j => (hL i j).trans hpow) hAnn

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
      (T ⊗ₖ T') := by
  have h1 : HasSplitExpansion v κ (7*H) d d 𝒩 T := h
  have h2 : HasSplitExpansion v κ (7*H) d d 𝒩' T' := h'
  exact HasSplitExpansion.kronecker_cardinality_free7
    (h1.mono_cutoff (by linarith)) h2 hH hc hc' b b'

#print axioms Nightfall.GLN.near_kronecker_7
#print axioms Nightfall.GLN.HasBoundedExpansion.kronecker_7
#print axioms Nightfall.GLN.HasSplitExpansion.kronecker_cardinality_free7
#print axioms Nightfall.GLN.split_tensor_product_formula_cardinality_free7
end Nightfall.GLN
