module

public import ArithmeticTensor

@[expose] public section


/-! Sharpening: separate the number of expansion summands from the size
of each annihilator dictionary. The former is not bounded by H; only the
latter is used in near-Kronecker transfer. Product-formula error depends
on summand count alone, while the resulting dictionary counts both.
-/
noncomputable section
namespace Nightfall.GLN
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

def HasSplitExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s : ℝ)
    (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp t ∧
  (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F,
    (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧ NearMatrix (exp H) F (S i) ∧
    F.card ≤ exp s ∧ ∀ f ∈ F, 𝒩 (e i - r) f

theorem HasSplitExpansion.mono_cutoff
    {K α β : Type} [Field K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H H' t s : ℝ} {𝒩 : ℝ → Matrix α β ℤ → Prop}
    {T : Matrix α β (Pol K)} (h : HasSplitExpansion v κ H t s 𝒩 T) (hH : H' ≤ H) :
    HasSplitExpansion v κ H' t s 𝒩 T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI, hT, fun i => ?_⟩
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  exact ⟨r, F, h1, fun ℓ hℓ hAnn => h2 ℓ (fun a b => (hℓ a b).trans (Real.exp_le_exp.mpr hH)) hAnn, h3, h4⟩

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
      (T ⊗ₖ T') := by
  classical
  rintro ⟨I, _, e, S, hI, hT, h⟩ ⟨I', _, e', S', hI', hT', h'⟩ hH hs hs' c c' b b'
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

theorem HasSplitExpansion.mono_pred
    {K α β : Type} [Field K] [Fintype α] [Fintype β]
    {v : AbsoluteValue K ℝ} {κ H t s : ℝ}
    {N N' : ℝ → Matrix α β ℤ → Prop} {T : Matrix α β (Pol K)}
    (h : HasSplitExpansion v κ H t s N T)
    (hN : ∀ a f, N a f → N' a f) : HasSplitExpansion v κ H t s N' T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI, hT, fun i => ?_⟩
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  exact ⟨r, F, h1, h2, h3, fun f hf => hN _ _ (h4 f hf)⟩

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
      (F.card : ℝ) ≤ ∑ p, exp (t p) * exp (s p) ∧ ∀ f ∈ F, N (X + e) f := by
  classical
  choose I _ E S hI hS r F h1 h2 h3 h4 using h
  refine ⟨(Finset.univ.biUnion fun p => Finset.univ.biUnion (F p)).filter (N (X + e)),
    fun ℓ hℓ hF => ?_, ?_, fun f hf => (Finset.mem_filter.1 hf).2⟩
  swap
  · refine (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))).trans ?_
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    calc
      _ ≤ ∑ _ : I p, exp (s p) := Finset.sum_le_sum fun i _ => h3 p i
      _ = card (I p) * exp (s p) := by simp
      _ ≤ _ := by gcongr; exact hI p
  by_contra h0
  have small (p) : HasLogSizeLe (V p) κ (x p - X + κ * (H + c + t p)) (matrixPair ℓ (T.map (·.coeff e))) := by
    have : matrixPair ℓ (T.map (·.coeff e)) = ∑ i, if E p i = e then matrixPair ℓ (S p i) else 0 := by
      simp only [matrixPair, Matrix.map_apply, hS p, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        Finset.mul_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [Finset.sum_comm (t := (.univ : Finset (I p)))]
      simp
    rw [this]
    refine (HasLogSizeLe.sum' (r := κ * H + (x p - X) + κ * c) (fun i _ => ?_) hκ (hI p)).mono' (by linarith)
    split_ifs with he
    swap; · exact HasLogSizeLe.zero'
    by_cases hr : r p i ≤ x p - X
    · rw [matrixPair, ← Fintype.sum_prod_type']
      exact .sum' (fun _ _ => (HasLogSizeLe.int' hκ (hℓ _ _)).mul ((h1 _ _ _ _).mono' hr)) hκ hc
    · rw [h2 p i ℓ hℓ fun f hf => hF f (Finset.mem_filter.2
        ⟨by simpa using ⟨p, i, hf⟩, hN (by linarith) (h4 p i f hf)⟩)]
      exact HasLogSizeLe.zero'
  have hprod := Real.log_nonneg (hO (matrixPair ℓ (T.map (·.coeff e))) (sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (intCast_mem _ _) (hT _ _)) h0)
  rw [Real.log_prod fun p _ => (V p).ne_zero h0] at hprod
  have h5 := Finset.sum_le_sum (s := .univ) fun p _ => small p h0
  rw [← Finset.mul_sum] at h5
  linarith [mul_nonneg hκ hprod]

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
      ∀ f ∈ F, TensorCost N N' (X + e) f := by
  have localExpansion (p : P) : HasSplitExpansion (V p) κ H (t p + t' p) (s p + s' p)
      (fun z => TensorCost N N' (x p + y p + z)) (T ⊗ₖ T') := by
    apply (HasSplitExpansion.kronecker
      ((h p).mono_cutoff (hA p)) ((h' p).mono_cutoff (hB p)) hH (hs p) (hs' p) hc₁ hc₂
      (fun _ _ h => hb _ _ h) (fun _ _ h => hb' _ _ h)).mono_pred
    intro z g hg
    obtain ⟨a, b, f, f', ha, hb, heq, hg⟩ := hg
    exact ⟨x p + a, y p + b, f, f', ha, hb, by linarith, hg⟩
  exact HasSplitExpansion.product_formula (N := TensorCost N N')
    (fun {a b f} hab hf => TensorCost.mono (N := N) (N' := N') (@hN) hab hf) hO localExpansion hκ hc hX e hT


#print axioms Nightfall.GLN.HasSplitExpansion.kronecker
#print axioms Nightfall.GLN.HasSplitExpansion.product_formula
#print axioms Nightfall.GLN.split_tensor_product_formula
end Nightfall.GLN
