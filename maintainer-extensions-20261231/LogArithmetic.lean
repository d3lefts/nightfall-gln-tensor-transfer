import LogTransfer
import Arithmetic7
namespace Nightfall.GLN
noncomputable section
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

theorem logCutoff_exp {H : ℝ} (hH : 0 < H) : logCutoff (exp H) = exp (5*H + log H + log 9) := by
  rw [logCutoff,Real.log_exp,Real.exp_add,Real.exp_add,Real.exp_log hH,Real.exp_log (by norm_num : (0:ℝ)<9),← Real.exp_nat_mul]
  norm_num
  ring

theorem HasSplitExpansion.kronecker_cardinality_free5log
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H t t' s s' : ℝ}
    {𝒩 : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)} :
    HasSplitExpansion v κ (4 * H) t s 𝒩 T →
    HasSplitExpansion v κ (5 * H + Real.log H + Real.log 9) t' s' 𝒩' T' →
    Real.log 10 ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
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
  have g2' : NearMatrix (logCutoff (exp H)) F' (S' i.2) := by
    rw [logCutoff_exp (by linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤10)])]
    exact g2
  refine ⟨r + r', .image₂ (· ⊗ₖ ·) F F', fun _ _ => (h1 _ _).mul (g1 _ _),
    near_kronecker_asymmetric_cardinality_free5log (by rw [← Real.exp_log (by norm_num : (0:ℝ)<10)]; exact Real.exp_le_exp.mpr hH) c c'
      (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
      (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2' g2', ?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_, _, _, _, h4 f hf, g4 f' hf', by ring, rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul, Real.exp_add]; gcongr

theorem split_tensor_product_formula_cardinality_free5log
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
    (hA : ∀ p, 4*H ≤ A p) (hB : ∀ p, 5*H + Real.log H + Real.log 9 ≤ B p)
    (hκ : 0 ≤ κ) (hH : Real.log 10 ≤ H) 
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
    apply (HasSplitExpansion.kronecker_cardinality_free5log
      ((h p).mono_cutoff (hA p)) ((h' p).mono_cutoff (hB p)) hH hc₁ hc₂
      (fun _ _ h => hb _ _ h) (fun _ _ h => hb' _ _ h)).mono_pred
    intro z g hg
    obtain ⟨a, b, f, f', ha, hb, heq, hg⟩ := hg
    exact ⟨x p + a, y p + b, f, f', ha, hb, by linarith, hg⟩
  exact HasSplitExpansion.product_formula (N := TensorCost N N')
    (fun {a b f} hab hf => TensorCost.mono (N := N) (N' := N') (@hN) hab hf) hO localExpansion hκ hc hX e hT

/-- Sixth-power universal cutoff for m ≥ 32 (no coordinate model required). -/
theorem logCutoff_le_six {m : ℝ} (hm : 32 ≤ m) : logCutoff m ≤ m^6 := by
  have hlog32 : Real.log 32 < (7/2:ℝ) := by
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]
    norm_num
    linarith [log_two_lt_seven_tenths]
  have ht : Real.log m ≤ Real.log 32 + (m-32)/32 := by
    have h := Real.log_le_sub_one_of_pos (x:=m/32) (by positivity)
    rw [Real.log_div (by positivity : m ≠ 0) (by norm_num)] at h
    linarith
  have h9 : 9*Real.log m ≤ m := by linarith
  unfold logCutoff
  calc
    _ = m^5*(9*Real.log m) := by ring
    _ ≤ m^5*m := by gcongr
    _ = m^6 := by ring

/-- Explicit improvement to arbitrarily near exponent 5 in log height. -/
theorem logCutoff_asymptotic (δ : ℝ) (hδ : 0 < δ) :
    ∃ H0 : ℝ, Real.log 10 ≤ H0 ∧ ∀ H ≥ H0, 5*H+Real.log H+Real.log 9 ≤ (5+δ)*H := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.def (show 0 < δ/2 by linarith))
  let H0 := max (Real.log 10) (max b (max 1 (2*Real.log 9/δ)))
  refine ⟨H0,le_max_left _ _,fun H hH => ?_⟩
  have hbH : b ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have h1 : 1 ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have h9 : (2*Real.log 9/δ) ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hh := hb H hbH
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤H)] at hh
  have hlog : Real.log H ≤ δ/2*H := (le_abs_self _).trans hh
  have hbound : 2*Real.log 9 ≤ H*δ := (div_le_iff₀ hδ).mp h9
  nlinarith

/-- Direct sixth-power matrix adapter at common height at least 32. -/
theorem near_kronecker_asymmetric_cardinality_free6large
    {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
    {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
    {T : Matrix α β K} {T' : Matrix α' β' K}
    (hm : 32 ≤ m) (h1 : card (α × β) ≤ m) (h2 : card (α' × β') ≤ m)
    (hf : ∀ f ∈ F,BddMatrix m f) (hg : ∀ g ∈ F',BddMatrix m g)
    (hfg : ∀ f ∈ F,∀ g ∈ F',f ⊗ₖ g ∈ G)
    (hT : NearMatrix (m^4) F T) (hU : NearMatrix (m^6) F' T') : NearMatrix m G (T ⊗ₖ T') := by
  apply near_kronecker_asymmetric_cardinality_free5log (by linarith) h1 h2 hf hg hfg hT
  intro l hl ha
  exact hU l (fun i j => (hl i j).trans (logCutoff_le_six hm)) ha

#print axioms near_kronecker_asymmetric_cardinality_free6large
#print axioms logCutoff_le_six
#print axioms logCutoff_asymptotic
#print axioms logCutoff_exp
#print axioms HasSplitExpansion.kronecker_cardinality_free5log
#print axioms split_tensor_product_formula_cardinality_free5log
end
end Nightfall.GLN
