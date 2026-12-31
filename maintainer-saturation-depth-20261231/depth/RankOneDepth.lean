module
public import GLNQuantitative
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Price.Cuts

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma eval_add_form (f g : ι → ℤ) (x : ι → ℝ) :
    evalK (f+g) x = evalK f x + evalK g x := by
  simp [evalK,add_mul,Finset.sum_add_distrib]

lemma eval_scale_form (q : ℤ) (f : ι → ℤ) (x : ι → ℝ) :
    evalK (q • f) x = (q : ℝ) * evalK f x := by
  simp [evalK,Finset.mul_sum,mul_assoc]

lemma eval_sub_form (f g : ι → ℤ) (x : ι → ℝ) :
    evalK (f-g) x = evalK f x - evalK g x := by
  simp [evalK,sub_mul,Finset.sum_sub_distrib]

lemma eval_unit_form (i : ι) (x : ι → ℝ) : evalK (unitV i) x = x i := by
  simp [evalK,unitV]

/-- If the subgroup of integer pairings with a nonzero vector has no positive
element below one, that vector is a scalar ≥1 times a nonzero integral
vector. This includes irrational real vectors; no rationality hypothesis. -/
theorem no_small_pairing_integral (x : ι → ℝ) (hx : x ≠ 0)
    (h : ∀ f : ι → ℤ, 0 < evalK f x → 1 ≤ evalK f x) :
    ∃ (t : ℝ) (z : ι → ℤ) (f : ι → ℤ),
      1 ≤ t ∧ integral ℝ z ≠ 0 ∧ x = t • integral ℝ z ∧ evalK f x = t := by
  classical
  let A : Set ℝ := {r | 0 < r ∧ ∃ f : ι → ℤ, evalK f x = r}
  have hne : A.Nonempty := by
    have hi : ∃ i, x i ≠ 0 := by
      by_contra! he
      exact hx (funext he)
    obtain ⟨i,hi⟩ := hi
    rcases lt_or_gt_of_ne hi with hn|hp
    · exact ⟨-x i, by linarith, -unitV i, by rw [minus_ev,eval_unit_form]⟩
    · exact ⟨x i,hp,unitV i,eval_unit_form _ _⟩
  have hlo : ∀ r ∈ A, 1 ≤ r := by
    rintro _ ⟨hp,f,rfl⟩
    exact h f hp
  have hb : BddBelow A := ⟨1,hlo⟩
  obtain ⟨t,ht,htlt⟩ := exists_lt_of_csInf_lt hne (show sInf A < sInf A + 1 by linarith)
  obtain ⟨htp,f,hf⟩ := ht
  have hmin : ∀ s ∈ A, t ≤ s := by
    rintro s ⟨hsp,g,hg⟩
    by_contra! hst
    have hsl := csInf_le hb (show s ∈ A from ⟨hsp,g,hg⟩)
    have hs := h (f-g) (by rw [eval_sub_form,hf,hg]; linarith)
    rw [eval_sub_form,hf,hg] at hs
    linarith
  have ht1 : 1 ≤ t := hlo t ⟨htp,f,hf⟩
  let z : ι → ℤ := fun i => ⌊x i / t⌋
  have heq (i : ι) : x i = (z i : ℝ) * t := by
    have hfl := Int.floor_le (x i / t)
    have hfu := Int.lt_floor_add_one (x i / t)
    have ha : (z i : ℝ) * t ≤ x i := (le_div_iff₀ htp).mp hfl
    have hb' : x i < ((z i : ℝ)+1)*t := (div_lt_iff₀ htp).mp hfu
    have hr : x i - (z i : ℝ)*t < t := by linarith
    by_contra! hneq
    have hpos : 0 < x i - (z i : ℝ)*t := by rcases lt_or_gt_of_ne hneq with hh|hh <;> linarith
    have hmem : x i - (z i : ℝ)*t ∈ A := by
      refine ⟨hpos,unitV i - z i • f,?_⟩
      rw [eval_sub_form,eval_scale_form,eval_unit_form,hf]
    linarith [hmin _ hmem]
  have he : x = t • integral ℝ z := by
    funext i
    simp only [integral,Pi.smul_apply,smul_eq_mul]
    rw [heq i,mul_comm]
  exact ⟨t,z,f,ht1,fun hz => hx (by rw [he,hz,smul_zero]),he,hf⟩

variable {S : Rules ι} {lo hi : ι → ℤ} {M : ι → ℤ}

/-- Both signs of a strip narrower than one are derivable in one integer round. -/
theorem thin_signed_cut (hb : BoxAt S 0 lo hi)
    {f : ι → ℤ} (h : ∀ x ∈ realFeasible S, |evalK f x| < 1) :
    Merge.Both S 1 f := by
  constructor
  · exact real_cut hb (b := 0) fun x hx => by simpa using (le_abs_self _).trans_lt (h x hx)
  · exact real_cut hb (f := -f) (b := 0) fun x hx => by
      rw [minus_ev]
      simpa using (neg_le_abs _).trans_lt (h x hx)

/-- If the maximal line parameter has a small positive integer pairing, the
Euclidean division of every integer form by that pairing expresses it as
the sum of two signed thin forms; no second rounding step is needed. -/
theorem one_round_of_thin_line (hb : BoxAt S 0 lo hi) (x : ι → ℝ)
    (hlin : ∀ y ∈ realFeasible S, ∃ a : ℝ, |a| ≤ 1 ∧ y = a • x)
    {f : ι → ℤ} (hp : 0 < evalK f x) (ht : evalK f x < 1) :
    DerAt S 1 M 0 := by
  let q : ℤ := ⌊evalK M x / evalK f x⌋
  let g : ι → ℤ := M - q • f
  have hfthin : ∀ y ∈ realFeasible S, |evalK f y| < 1 := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := hlin y hy
    rw [ev_smul,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left hp.le ha).trans_lt ht
  have hg0 : 0 ≤ evalK g x := by
    change _ ≤ evalK (M - q • f) x
    rw [eval_sub_form,eval_scale_form]
    exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le _))
  have hglt : evalK g x < evalK f x := by
    change evalK (M - q • f) x < evalK f x
    rw [eval_sub_form,eval_scale_form]
    have h' := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (evalK M x / evalK f x))
    linarith
  have hgthin : ∀ y ∈ realFeasible S, |evalK g y| < 1 := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := hlin y hy
    rw [ev_smul,abs_mul,abs_of_nonneg hg0]
    exact (mul_le_of_le_one_left hg0 ha).trans_lt (hglt.trans ht)
  have hq := Merge.Both.scale (thin_signed_cut hb hfthin) q
  have hgg := (thin_signed_cut hb hgthin).1
  have hsum := hgg.add hq
  simpa [g] using hsum

/-- A bounded real feasible set containing zero whose span has dimension
at most one admits depth ONE for every integral equality valid on its
integral points. No symmetry, rational line, or flatness hypothesis is used. -/
theorem slice_rank_one_exact (hb : BoxAt S 0 lo hi)
    (h0 : (0 : ι → ℝ) ∈ realFeasible S)
    (hd : Module.finrank ℝ (Submodule.span ℝ (realFeasible S)) ≤ 1)
    (hv : ∀ z, Valid S z → pairZ z M = 0) : DerAt S 1 M 0 := by
  classical
  let K := realFeasible S
  by_cases hez : ∀ y ∈ K, y = (0 : ι → ℝ)
  · exact real_cut hb (b := 0) fun y hy => by rw [hez y hy,ev_zero]; norm_num
  push Not at hez
  obtain ⟨y,hy,hy0⟩ := hez
  have hdim : Module.finrank ℝ (Submodule.span ℝ K) = 1 := by
    have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ K) := by
      apply Nat.pos_of_ne_zero
      intro hn
      have hs : y ∈ Submodule.span ℝ K := Submodule.subset_span hy
      rw [Submodule.finrank_eq_zero.mp hn,Submodule.mem_bot] at hs
      exact hy0 hs
    change Module.finrank ℝ (Submodule.span ℝ K) ≤ 1 at hd
    omega
  by_cases hz : ∃ z : ι → ℤ, integral ℝ z ∈ K ∧ integral ℝ z ≠ 0
  · obtain ⟨z,hzm,hzn⟩ := hz
    have hs := eq_span_singleton_of_mem_of_finrank_eq_one hdim
      (Submodule.subset_span hzm : integral ℝ z ∈ Submodule.span ℝ K) hzn
    have hvz := hv z ((valid_iff_integral_real S z).mpr hzm)
    apply real_cut hb (b := 0)
    intro w hw
    have hm : w ∈ Submodule.span ℝ K := Submodule.subset_span hw
    rw [hs] at hm
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    rw [←ha,ev_smul,ev_int,hvz,Int.cast_zero,mul_zero]
    norm_num
  · push Not at hz
    have hi : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact hy0 (funext h)
    obtain ⟨i,hi⟩ := hi
    obtain ⟨x,hx,hmax⟩ := (realFeasible_compact hb).exists_isMaxOn ⟨0,h0⟩
      ((continuous_apply i).abs.continuousOn)
    have hxpos : 0 < |x i| := (abs_pos.mpr hi).trans_le (hmax hy)
    have hx0 : x ≠ 0 := by intro h; subst x; simp at hxpos
    have hs := eq_span_singleton_of_mem_of_finrank_eq_one hdim
      (Submodule.subset_span hx : x ∈ Submodule.span ℝ K) hx0
    have hlin : ∀ w ∈ K, ∃ a : ℝ, |a| ≤ 1 ∧ w = a • x := by
      intro w hw
      have hm : w ∈ Submodule.span ℝ K := Submodule.subset_span hw
      rw [hs] at hm
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hm
      refine ⟨a,?_,rfl⟩
      have hv := hmax hw
      change |a*x i| ≤ |x i| at hv
      rw [abs_mul] at hv
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) hxpos]
    have hsmall : ∃ f : ι → ℤ, 0 < evalK f x ∧ evalK f x < 1 := by
      by_contra! hn
      obtain ⟨t,z,_,ht,hzn,he,_⟩ := no_small_pairing_integral x hx0 hn
      have ht0 : 0 < t := by linarith
      have hmem : integral ℝ z ∈ K := by
        have he' : integral ℝ z = t⁻¹ • x := by rw [he,smul_smul,inv_mul_cancel₀ ht0.ne',one_smul]
        rw [he']
        have ht1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
        simpa using (realFeasible_convex S hx h0 (show 0 ≤ t⁻¹ by positivity)
          (show 0 ≤ 1-t⁻¹ by linarith) (by ring : t⁻¹+(1-t⁻¹)=1))
      exact hzn (hz z hmem)
    obtain ⟨f,hfp,hft⟩ := hsmall
    exact one_round_of_thin_line hb x hlin hfp hft

theorem near_rank_one_depth_iff {κ γ : Type} [LinearOrder γ]
    {F : κ → ι → ℤ} {c : κ → γ} {C : γ} {B : ℤ}
    (hB : 0 ≤ B)
    (hd : Module.finrank ℝ (Submodule.span ℝ (realFeasible (premises B F c C))) ≤ 1) :
    Near (B : ℚ) (Pool F c C) M ↔ DerAt (premises B F c C) 1 M 0 := by
  refine ⟨fun h => ?_,fun h => near_iff_der.mpr h.forget⟩
  apply slice_rank_one_exact signed_box_at (premises_slice.zero (by exact_mod_cast hB)) hd
  intro z hz
  obtain ⟨hh,ha⟩ := valid_iff.mp hz
  exact h z hh ha

variable {κ α β K : Type}
  [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq β]
  [Field K] [CharZero K]
  {D : κ → Matrix α β ℤ} {p : κ → ℝ} {C : ℝ}
  {H : ℝ} {U : Matrix α β K}

theorem matrix_rank_one_depth_iff (hH : 0 ≤ H)
    (hd : Module.finrank ℝ (Submodule.span ℝ
      (realFeasible (premises ⌊H⌋ (flat ∘ D) p C))) ≤ 1) :
    NearMatrix H (offered D p C) U ↔
      CertificateAt 1 ⌊H⌋ (flat ∘ D) p C (entries U) := by
  have hb : 0 ≤ ⌊H⌋ := Int.le_floor.mpr (by simpa using hH)
  rw [near_matrix_certificate]
  constructor
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (near_rank_one_depth_iff hb hd).mp (near_iff_der.mpr (h j))⟩
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (h j).forget⟩

#print axioms matrix_rank_one_depth_iff
#print axioms no_small_pairing_integral
#print axioms thin_signed_cut
#print axioms one_round_of_thin_line
#print axioms slice_rank_one_exact
#print axioms near_rank_one_depth_iff

end Nightfall.GLN.Price.Cuts
end
