module
public import MixedPlaceRecovery
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Finset
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker
open scoped BigOperators

/-- Split local expansion with distinct exponent labels. This is the natural
coefficient-sparse case; no injectivity is inferred from arbitrary expansions. -/
def HasInjectiveExpansion {K α β : Type} [Field K] [Fintype α] [Fintype β]
    (v : AbsoluteValue K ℝ) (κ H t s : ℝ)
    (N : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (E : I → ℝ) (S : I → Matrix α β K), Function.Injective E ∧
    card I ≤ exp t ∧ (∀ a b, T a b = ∑ i, single (E i) (S i a b)) ∧
    ∀ i, ∃ r F, (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧
      NearMatrix (exp H) F (S i) ∧ F.card ≤ exp s ∧ ∀ f ∈ F, N (E i-r) f

/-- A fixed coefficient of the tensor product uses at most min of the two
summand counts when both input exponent labels are distinct. -/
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
      ((T ⊗ₖ T').map (·.coeff e)) := by
  classical
  obtain ⟨I, _, E, S, he, hI, hT, h⟩ := h
  obtain ⟨I', _, E', S', he', hI', hT', h'⟩ := h'
  let J := {p : I × I' // E p.1 + E' p.2 = e}
  have hJ1 : Function.Injective (fun p : J => p.val.1) := by
    intro p q hh
    apply Subtype.ext
    change p.val.1=q.val.1 at hh
    apply Prod.ext hh
    apply he'
    have hp := p.property
    have hq := q.property
    rw [hh] at hp
    linarith
  have hJ2 : Function.Injective (fun p : J => p.val.2) := by
    intro p q hh
    apply Subtype.ext
    change p.val.2=q.val.2 at hh
    apply Prod.ext _ hh
    apply he
    have hp := p.property
    have hq := q.property
    rw [hh] at hp
    linarith
  refine ⟨J,inferInstance,fun p => S p.val.1 ⊗ₖ S' p.val.2,?_,?_,fun p => ?_⟩
  · rcases le_total t t' with hh | hh
    · rw [min_eq_left hh]
      exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hJ1)).trans hI
    · rw [min_eq_right hh]
      exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hJ2)).trans hI' 
  · intro a b
    change ((T a.1 b.1)*(T' a.2 b.2)).coeff e =
      ∑ p : J, S p.val.1 a.1 b.1 * S' p.val.2 a.2 b.2
    simp only [hT,hT',Finset.sum_mul_sum,
      AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    rw [← Fintype.sum_prod_type (fun p : I × I' => if E p.1+E' p.2=e then S p.1 a.1 b.1*S' p.2 a.2 b.2 else 0)]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp [J]
  · obtain ⟨r,F,h1,h2,h3,h4⟩ := h p.val.1
    obtain ⟨r',F',g1,g2,g3,g4⟩ := h' p.val.2
    have h2' : NearMatrix ((exp H)^4) F (S p.val.1) := by
      simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using h2
    have g2' : NearMatrix ((exp H)^7) F' (S' p.val.2) := by
      simpa only [← Real.exp_nat_mul,Nat.cast_ofNat] using g2
    refine ⟨r+r',.image₂ (· ⊗ₖ ·) F F',fun _ _ => (h1 _ _).mul (g1 _ _),
      near_kronecker_asymmetric_cardinality_free7 (by linarith [Real.add_one_le_exp H]) hc hc'
        (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
        (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2' g2',?_,?_⟩
    · refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
      rw [Nat.cast_mul,Real.exp_add]; gcongr
    · refine Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_,_,_,_,h4 f hf,g4 f' hf',?_,rfl⟩
      have hp := p.property
      linarith

theorem HasInjectiveExpansion.mono_cutoff
    {K α β : Type} [Field K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H H' t s : ℝ} {N : ℝ → Matrix α β ℤ → Prop} {T : Matrix α β (Pol K)}
    (h : HasInjectiveExpansion v κ H t s N T) (hH : H' ≤ H) :
    HasInjectiveExpansion v κ H' t s N T := by
  obtain ⟨I,_,E,S,he,hI,hT,h⟩ := h
  refine ⟨I,_,E,S,he,hI,hT,fun i => ?_⟩
  obtain ⟨r,F,h1,h2,h3,h4⟩ := h i
  exact ⟨r,F,h1,fun ℓ hℓ hAnn => h2 ℓ (fun a b => (hℓ a b).trans (Real.exp_le_exp.mpr hH)) hAnn,h3,h4⟩

theorem HasCoefficientSlice.mono_pred
    {K α β : Type} [Field K] [Fintype α] [Fintype β] {v : AbsoluteValue K ℝ}
    {κ H t s e : ℝ} {N N' : ℝ → Matrix α β ℤ → Prop} {M : Matrix α β K}
    (h : HasCoefficientSlice v κ H t s e N M) (hN : ∀ a f, N a f → N' a f) :
    HasCoefficientSlice v κ H t s e N' M := by
  obtain ⟨I,_,S,hI,hM,h⟩ := h
  refine ⟨I,_,S,hI,hM,fun i => ?_⟩
  obtain ⟨r,F,h1,h2,h3,h4⟩ := h i
  exact ⟨r,F,h1,h2,h3,fun f hf => hN _ _ (h4 f hf)⟩

/-- Actual 4/7 finite arithmetic consumer: lossless nonarchimedean places,
matched coefficient summands only at archimedean places, unrestricted dictionary sizes. -/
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
      ∀ f ∈ F, TensorCost N N' (X+e) f := by
  have localSlice (p : P) : HasCoefficientSlice (V p) κ H (min (t p) (t' p)) (s p+s' p) e
      (fun z => TensorCost N N' (x p+y p+z)) ((T ⊗ₖ T').map (·.coeff e)) := by
    apply (HasInjectiveExpansion.matched_slice ((h p).mono_cutoff (hA p)) ((h' p).mono_cutoff (hB p))
      hH hc₁ hc₂ (fun _ _ h => hb _ _ h) (fun _ _ h => hb' _ _ h)).mono_pred
    intro z g hg
    obtain ⟨a,b,f,f',ha,hb,heq,hg⟩ := hg
    exact ⟨x p+a,y p+b,f,f',ha,hb,by linarith,hg⟩
  exact HasCoefficientSlice.product_formula_mixed arch hu
    (fun {a b f} hab hf => TensorCost.mono (N := N) (N' := N') (@hN) hab hf)
    hO localSlice hκ hc hX hT

#print axioms HasInjectiveExpansion.matched_slice
#print axioms matched_tensor_product_formula_mixed
end Nightfall.GLN
