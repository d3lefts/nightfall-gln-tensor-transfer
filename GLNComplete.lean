module

public import GLNExactPrice
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # GLN matrix recovery and universal prices
NIGHTFALL Research · 30 December 2026 · v3.0 -/

/-! ## Bounds -/
/-! Linear inequalities and Chvátal–Gomory rounding for integral GLN tests. -/
namespace Nightfall.GLN.Price.Cuts

abbrev Rules (ι : Type) := (ι → ℤ) → ℤ → Prop

/-- A finite derivation of the inequality l · f ≤ b from the inequalities S. -/
inductive Der {ι : Type} (S : Rules ι) : (ι → ℤ) → ℤ → Prop
  | hyp {f b} : S f b → Der S f b
  | zero : Der S 0 0
  | add {f g b c} : Der S f b → Der S g c → Der S (f + g) (b + c)
  | scale {f b} (d : ℤ) : 0 ≤ d → Der S f b → Der S (d • f) (d * b)
  | weak {f b c} : Der S f b → b ≤ c → Der S f c
  | cut {f b c} (d : ℤ) : 0 < d → Der S (d • f) b → b < d * (c + 1) → Der S f c

variable {ι : Type} {S T : Rules ι} {f g : ι → ℤ} {b c : ℤ}

def extra (S : Rules ι) (a : ι → ℤ) (u : ℤ) : Rules ι :=
  fun f b => S f b ∨ (f = a ∧ b = u)

theorem bind (h : Der S f b) (ht : ∀ v m, S v m → Der T v m) : Der T f b := by
  induction h with
  | hyp h => exact ht _ _ h
  | zero => exact .zero
  | add _ _ hi hj => exact .add hi hj
  | scale d hd _ hi => exact .scale d hd hi
  | weak _ h hi => exact .weak hi h
  | cut d hd _ hc hi => exact .cut d hd hi hc

theorem under (h : Der S f b) (g : ι → ℤ) (c : ℤ) : Der (extra S g c) f b :=
  bind h fun _ _ hs => .hyp (Or.inl hs)

variable [Fintype ι]

def Valid (S : Rules ι) (l : ι → ℤ) : Prop :=
  ∀ f b, S f b → pairZ l f ≤ b

def unitV [DecidableEq ι] (i : ι) : ι → ℤ := fun j => if i = j then 1 else 0

@[simp] theorem dot_zero (l : ι → ℤ) : pairZ l 0 = 0 := by simp [pairZ]
@[simp] theorem dot_neg (l f : ι → ℤ) : pairZ l (-f) = -pairZ l f := by
  simp [pairZ, Finset.sum_neg_distrib]
@[simp] theorem dot_add (l f g : ι → ℤ) :
    pairZ l (f+g) = pairZ l f + pairZ l g := by
  simp [pairZ,mul_add,Finset.sum_add_distrib]
@[simp] theorem dot_scale (l f : ι → ℤ) (d : ℤ) :
    pairZ l (d • f) = d * pairZ l f := by
  simp only [pairZ,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
@[simp] theorem dot_unit [DecidableEq ι] (l : ι → ℤ) (i : ι) :
    pairZ l (unitV i) = l i := by simp [pairZ,unitV]

theorem sound {l : ι → ℤ} (h : Der S f b) (hl : Valid S l) : pairZ l f ≤ b := by
  induction h with
  | hyp h => exact hl _ _ h
  | zero => simp
  | add _ _ hi hj => rw [dot_add]; exact add_le_add hi hj
  | scale d hd _ hi => rw [dot_scale]; exact mul_le_mul_of_nonneg_left hi hd
  | weak _ h hi => exact hi.trans h
  | cut d hd _ hc hi =>
    rw [dot_scale] at hi
    have := (mul_lt_mul_iff_right₀ hd).mp (hi.trans_lt hc)
    omega

end Nightfall.GLN.Price.Cuts

/-! ## Lift -/
/-! Classical face lifting for Chvátal–Gomory derivations. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} {S : Rules ι} {a f : ι → ℤ} {u b : ℤ}

/-- An inequality derived on the face where a valid bound is tight
lifts after adding a nonnegative integral multiple of that bound. -/
theorem lift_face (ha : Der S a u) (h : Der (extra S (-a) (-u)) f b) :
    ∃ t : ℤ, 0 ≤ t ∧ Der S (f + t • a) (b + t*u) := by
  induction h with
  | hyp h =>
    rcases h with hs | ⟨rfl,rfl⟩
    · exact ⟨0,le_rfl,by simpa using Der.hyp hs⟩
    · exact ⟨1,by decide,by simpa using (Der.zero (S := S))⟩
  | zero => exact ⟨0,le_rfl,by simpa using (Der.zero (S := S))⟩
  | @add f g b c _ _ ih jh =>
    obtain ⟨t,ht,hi⟩ := ih
    obtain ⟨s,hs,hj⟩ := jh
    refine ⟨t+s,add_nonneg ht hs,?_⟩
    rw [add_smul,add_mul,add_add_add_comm f g,add_add_add_comm b c]
    exact .add hi hj
  | @scale f b d hd _ ih =>
    obtain ⟨t,ht,hi⟩ := ih
    refine ⟨d*t,mul_nonneg hd ht,?_⟩
    rw [mul_smul,← smul_add,mul_assoc,← mul_add]
    exact .scale d hd hi
  | weak _ hbc ih =>
    obtain ⟨t,ht,hi⟩ := ih
    exact ⟨t,ht,.weak hi (add_le_add_left hbc _)⟩
  | @cut f b c d hd _ hbc ih =>
    obtain ⟨t,ht,hi⟩ := ih
    refine ⟨t,ht,?_⟩
    -- Add (d−1)t copies before rounding, so the coefficient of a is dt.
    have hd' : 0 ≤ (d-1)*t := mul_nonneg (by omega) ht
    have hk := hi.add (ha.scale _ hd')
    have he : d • f + t • a + ((d-1)*t) • a = d • (f + t • a) := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he] at hk
    exact .cut d hd hk (by linarith)

/-- Refuting the top face of an integral bound lowers it by one unit. -/
theorem lower_face (ha : Der S a u) (h : Der (extra S (-a) (-u)) 0 (-1)) :
    Der S a (u-1) := by
  obtain ⟨t,ht,hh⟩ := lift_face ha h
  have hk := hh.add ha
  have he : t • a + a = (t + 1) • a := by rw [add_smul,one_smul]
  rw [zero_add,he] at hk
  exact .cut (t+1) (by omega) hk (by ring_nf; omega)

end Nightfall.GLN.Price.Cuts

/-! ## Box -/
/-! Elementary facts about finite boxes and integer forms. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Rules ι} {lo hi : ι → ℤ} {v : ι → ℤ}

def Box (S : Rules ι) (lo hi : ι → ℤ) : Prop :=
  ∀ i, Der S (unitV i) (hi i) ∧ Der S (-unitV i) (-lo i)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_der {α : Type} (s : Finset α) (f : α → ι → ℤ) (b : α → ℤ)
    (h : ∀ i, Der S (f i) (b i)) :
    Der S (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Der.zero (S := S))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h i) ih

theorem expand_units (v : ι → ℤ) : ∑ i, v i • unitV i = v := by
  funext i
  simp [Finset.sum_apply, unitV]

theorem box_cap (h : Box S lo hi) (v : ι → ℤ) : ∃ b, Der S v b := by
  let b := fun i => if 0 ≤ v i then v i * hi i else v i * lo i
  have he (i) : Der S (v i • unitV i) (b i) := by
    unfold b
    split
    next hi' => exact .scale _ hi' (h i).1
    next hi' =>
      have hs := Der.scale (-v i) (by omega) (h i).2
      simpa using hs
  refine ⟨∑ i, b i, ?_⟩
  simpa only [expand_units] using sum_der Finset.univ _ _ he

theorem singleton_cap (h : Box S lo lo) (v : ι → ℤ) : Der S v (pairZ lo v) := by
  have he (i) : Der S (v i • unitV i) (lo i * v i) := by
    rw [mul_comm]
    by_cases hi : 0 ≤ v i
    · exact .scale _ hi (h i).1
    · simpa using Der.scale (-v i) (by omega) (h i).2
  simpa only [expand_units,pairZ] using sum_der Finset.univ _ _ he

theorem singleton_empty (h : Box S lo lo) (hem : ∀ l, ¬ Valid S l) : Der S 0 (-1) := by
  have hh := hem lo
  unfold Valid at hh
  push Not at hh
  obtain ⟨f,b,hs,hb⟩ := hh
  have hd := Der.add (Der.hyp hs) (singleton_cap h (-f))
  rw [add_neg_cancel,dot_neg] at hd
  exact hd.weak (by omega)

omit [Fintype ι] in
theorem inverted_box (h : Box S lo hi) {i} (hh : hi i < lo i) : Der S 0 (-1) := by
  have hd := Der.add (h i).1 (h i).2
  rw [add_neg_cancel] at hd
  exact hd.weak (by omega)

def width (lo hi : ι → ℤ) : ℕ := ∑ i, (hi i - lo i).toNat

theorem width_right {i : ι} (hi' : lo i < hi i) :
    width lo (Function.update hi i (hi i - 1)) < width lo hi := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases he : j = i
    · subst j; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne he]
  · exact ⟨i,Finset.mem_univ i,by simp only [Function.update_self]; omega⟩

theorem width_left {i : ι} (hi' : lo i < hi i) :
    width (Function.update lo i (hi i)) hi < width lo hi := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases he : j = i
    · subst j; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne he]
  · exact ⟨i,Finset.mem_univ i,by simp only [Function.update_self]; omega⟩

end Nightfall.GLN.Price.Cuts

/-! ## Complete -/
/-! Finite-box specialization of Chvátal's bounded-polyhedron closure theorem.
This is a proof of an established theorem, not a complexity bound. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Rules ι} {lo hi : ι → ℤ} {v : ι → ℤ}

private theorem refute_at (n : ℕ) (h : Box S lo hi) (hw : width lo hi ≤ n)
    (hem : ∀ l, ¬ Valid S l) : Der S 0 (-1) := by
  induction n using Nat.strong_induction_on generalizing S lo hi with
  | ind n ih =>
    by_cases heq : lo = hi
    · subst hi
      exact singleton_empty h hem
    by_cases bad : ∃ i, hi i < lo i
    · obtain ⟨i,hi⟩ := bad
      exact inverted_box h hi
    obtain ⟨i,hu⟩ : ∃ i, lo i < hi i := by
      by_contra hn
      apply heq
      funext i
      exact le_antisymm (le_of_not_gt (fun hl => bad ⟨i,hl⟩))
        (le_of_not_gt (fun hl => hn ⟨i,hl⟩))
    let T := extra S (-unitV i) (-(hi i))
    have hf : Box T (Function.update lo i (hi i)) hi := by
      intro j
      refine ⟨under (h j).1 _ _, ?_⟩
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact .hyp (Or.inr ⟨rfl,rfl⟩)
      · rw [Function.update_of_ne hj]
        exact under (h j).2 _ _
    have hem' : ∀ l, ¬ Valid T l := by
      intro l hv
      exact hem l (fun f b hb => hv f b (Or.inl hb))
    have contradiction_on_face := ih _ ((width_left hu).trans_le hw) hf le_rfl hem'
    have cap := lower_face (h i).1 contradiction_on_face
    have hs : Box S lo (Function.update hi i (hi i - 1)) := by
      intro j
      refine ⟨?_,(h j).2⟩
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact cap
      · rw [Function.update_of_ne hj]; exact (h j).1
    exact ih _ ((width_right hu).trans_le hw) hs le_rfl hem

theorem refute (h : Box S lo hi) (hem : ∀ l, ¬ Valid S l) : Der S 0 (-1) :=
  refute_at _ h le_rfl hem

private theorem tighten (h : Box S lo hi) {b : ℤ}
    (ht : ∀ l, Valid S l → pairZ l v ≤ b) (n : ℕ)
    (hd : Der S v (b + (n : ℤ))) : Der S v b := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    let u := b + (↑(n+1 : ℕ) : ℤ)
    let T := extra S (-v) (-u)
    have hb : Box T lo hi := fun i => ⟨under (h i).1 _ _,under (h i).2 _ _⟩
    have hn : ∀ l, ¬ Valid T l := by
      intro l hv
      have hu := hv (-v) (-u) (Or.inr ⟨rfl,rfl⟩)
      rw [dot_neg] at hu
      have hh := ht l (fun f c hc => hv f c (Or.inl hc))
      unfold u at hu
      omega
    have lower := lower_face hd (refute hb hn)
    exact ih (by convert lower using 1; omega)

/-- For bounded tests, an integral linear inequality has a finite derivation
if and only if it holds on every permitted integer test. -/
theorem complete (h : Box S lo hi) {b : ℤ} :
    Der S v b ↔ ∀ l, Valid S l → pairZ l v ≤ b := by
  refine ⟨fun hd _ hl => sound hd hl, fun ht => ?_⟩
  obtain ⟨u,hu⟩ := box_cap h v
  exact tighten h ht (u-b).toNat (hu.weak (by omega))

end Nightfall.GLN.Price.Cuts

/-! ## Certificate -/
/-! Certificates use only signed coordinate bounds and the equations of the
actual offers within the quoted cap. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder γ]
  {F : κ → ι → ℤ} {c : κ → γ} {C : γ} {B : ℤ} {l M : ι → ℤ}

def premises (B : ℤ) (F : κ → ι → ℤ) (c : κ → γ) (C : γ) : Rules ι :=
  fun f b => (b = B ∧ ∃ i, f = unitV i ∨ f = -unitV i) ∨
    (b = 0 ∧ ∃ k, c k ≤ C ∧ (f = F k ∨ f = -F k))

omit [Fintype ι] in
theorem signed_box :
    Box (premises B F c C) (fun _ => -B) (fun _ => B) := by
  intro i
  rw [neg_neg]
  exact ⟨.hyp (.inl ⟨rfl,i,.inl rfl⟩),.hyp (.inl ⟨rfl,i,.inr rfl⟩)⟩

theorem valid_iff :
    Valid (premises B F c C) l ↔ Height (B : ℚ) l ∧ Kills l (Pool F c C) := by
  rw [kills_iff]
  constructor
  · intro h
    constructor
    · intro i
      have hp := h (unitV i) B (.inl ⟨rfl,i,.inl rfl⟩)
      have hn := h (-unitV i) B (.inl ⟨rfl,i,.inr rfl⟩)
      rw [dot_unit] at hp
      rw [dot_neg,dot_unit] at hn
      have hh : |l i| ≤ B := abs_le.mpr ⟨by omega,hp⟩
      exact_mod_cast hh
    · intro k hk
      have hp := h (F k) 0 (.inr ⟨rfl,k,hk,.inl rfl⟩)
      have hn := h (-F k) 0 (.inr ⟨rfl,k,hk,.inr rfl⟩)
      rw [dot_neg] at hn
      omega
  · rintro ⟨hl,ha⟩ f b (⟨rfl,i,h⟩|⟨rfl,k,hk,h⟩)
    · have hh : |l i| ≤ b := by exact_mod_cast hl i
      rw [abs_le] at hh
      rcases h with rfl|rfl <;> simp only [dot_neg,dot_unit] <;> omega
    · rcases h with rfl|rfl <;> simp [ha k hk]

/-- One sign suffices because the GLN integer test set is centrally symmetric. -/
theorem near_iff_der :
    Near (B : ℚ) (Pool F c C) M ↔ Der (premises B F c C) M 0 := by
  rw [complete signed_box]
  constructor
  · intro h l hl
    have ht := valid_iff.mp hl
    exact (h l ht.1 ht.2).le
  · intro h l hl ha
    have hp := h l (valid_iff.mpr ⟨hl,ha⟩)
    have hn : Height (B : ℚ) (-l) := fun i => by simpa using hl i
    have hz : Kills (-l) (Pool F c C) := by
      intro r hr
      simpa [pair,Finset.sum_neg_distrib] using ha r hr
    have hh := h (-l) (valid_iff.mpr ⟨hn,hz⟩)
    have he : pairZ (-l) M = -pairZ l M := by simp [pairZ,Finset.sum_neg_distrib]
    rw [he] at hh
    omega

theorem exact_certificate [Fintype κ] [NoMinOrder γ] :
    Exact (B : ℚ) F c M C ↔
    Der (premises B F c C) M 0 ∧ ∃ l, Height (B : ℚ) l ∧ pairZ l M ≠ 0 ∧
      ∀ k, c k < C → pairZ l (F k) = 0 := by
  rw [exact_iff,near_iff_der]

theorem product_to_der {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    {v : ℚ} (hv : v ∈ Products (B : ℚ) S (Pool F c C) M) (hlt : v < 1) :
    Der (premises B F c C) M 0 :=
  near_iff_der.mp (recover_of_product hp hv hlt)

end Nightfall.GLN.Price.Cuts

/-! ## FieldReduction -/
/-! Uniform integral coordinates for a characteristic-zero field target. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [CharZero K]

private theorem integer_coordinates (q : ι → ℚ) :
    ∃ (d : ℕ) (m : ι → ℤ), 0 < d ∧ ∀ i, (m i : ℚ) = (d : ℚ) * q i := by
  classical
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hden : ∀ i, (q i).den ∣ d := fun i =>
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose a ha using hden
  refine ⟨d,fun i => (a i : ℤ) * (q i).num,hd,?_⟩
  intro i
  rw [Int.cast_mul, Int.cast_natCast, ha i, Nat.cast_mul, ← (q i).mul_den_eq_num]
  ring

/-- Expand the target in a rational basis of the span of its entries and clear
denominators rowwise. The resulting integral vectors work for all tests at once. -/
theorem field_coordinates (T : ι → K) :
    ∃ (J : Type) (_ : Fintype J) (M : J → ι → ℤ) (a : J → K),
      Fintype.card J ≤ Fintype.card ι ∧
      (∀ i, T i = ∑ j, a j * (M j i : K)) ∧
      ∀ l : ι → ℤ, (∑ i, (l i : K) * T i = 0) → ∀ j, pairZ l (M j) = 0 := by
  classical
  let V := Submodule.span ℚ (Set.range T)
  let : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range T)
  let v : ι → V := fun i => ⟨T i, Submodule.subset_span (Set.mem_range_self i)⟩
  let J := Fin (Module.finrank ℚ V)
  let b : Module.Basis J ℚ V := Module.finBasis ℚ V
  let q : J → ι → ℚ := fun j i => b.coord j (v i)
  choose d M hd hM using fun j => integer_coordinates (q j)
  refine ⟨J, inferInstance, M, fun j => (b j : K) / (d j : K), ?_, ?_, ?_⟩
  · rw [show Fintype.card J = Module.finrank ℚ V by simp [J]]
    exact finrank_range_le_card (R := ℚ) T
  · intro i
    have he := congrArg V.subtype (b.sum_repr (v i))
    rw [map_sum] at he
    refine he.symm.trans (Finset.sum_congr rfl ?_)
    intro j _
    have hK := congrArg (fun x : ℚ => (x : K)) (hM j i)
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at hK
    have hd0 : (d j : K) ≠ 0 := Nat.cast_ne_zero.mpr (hd j).ne'
    rw [map_smul, Rat.smul_def, hK, show q j i = b.repr (v i) j from rfl]
    change _ * (b j : K) = _
    field_simp
  · intro l hl j
    have hv : ∑ i, l i • v i = 0 := by
      apply Submodule.coe_eq_zero.mp
      change V.subtype (∑ i, l i • v i) = 0
      simp only [map_sum, map_zsmul, zsmul_eq_mul]
      exact hl
    have hq : ∑ i, (l i : ℚ) * q j i = 0 := by
      have h := congrArg (b.coord j) hv
      simp only [map_sum, map_zsmul, zsmul_eq_mul, map_zero] at h
      exact h
    have hm : (pairZ l (M j) : ℚ) = 0 := by
      simp only [pairZ, Int.cast_sum, Int.cast_mul, hM j, mul_left_comm (l _ : ℚ) (d j : ℚ),
        ← Finset.mul_sum, hq, mul_zero]
    exact_mod_cast hm

omit [CharZero K] in
/-- Any displayed field expansion gives the reverse implication directly. -/
theorem zero_of_coordinate_expansion {J : Type} [Fintype J]
    {T : ι → K} {M : J → ι → ℤ} {a : J → K} {l : ι → ℤ}
    (he : ∀ i, T i = ∑ j, a j * (M j i : K))
    (hz : ∀ j, pairZ l (M j) = 0) :
    ∑ i, (l i : K) * T i = 0 := by
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hh := congrArg (fun z : ℤ => (z : K)) (hz j)
  simp only [pairZ, Int.cast_sum, Int.cast_mul, Int.cast_zero] at hh
  simp only [mul_left_comm (l _ : K) (a j), ← Finset.mul_sum, hh, mul_zero]

theorem field_coordinates_iff (T : ι → K) :
    ∃ (J : Type) (_ : Fintype J) (M : J → ι → ℤ) (a : J → K),
      Fintype.card J ≤ Fintype.card ι ∧
      (∀ i, T i = ∑ j, a j * (M j i : K)) ∧
      ∀ l : ι → ℤ, (∑ i, (l i : K) * T i = 0) ↔ ∀ j, pairZ l (M j) = 0 := by
  obtain ⟨J,hJ,M,a,hc,he,ht⟩ := field_coordinates T
  exact ⟨J,hJ,M,a,hc,he,fun l => ⟨ht l,zero_of_coordinate_expansion he⟩⟩

end Nightfall.GLN.Price.Cuts

/-! ## FieldBridge -/
/-! Characteristic-zero certificates for priced GLN matrices. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts

variable {ι κ K : Type} [Fintype ι] [Field K]
  {B : ℤ} {F : κ → ι → ℤ} {c : κ → ℝ} {C : ℝ} {T : ι → K}

def evalK (l : ι → ℤ) (T : ι → K) : K := ∑ i, (l i : K) * T i

def Recovers (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) (C : ℝ) (T : ι → K) : Prop :=
  ∀ l, Height (B : ℚ) l → Kills l (Pool F c C) → evalK l T = 0

def integral (K : Type) [Field K] (m : ι → ℤ) : ι → K := fun i => m i

def generated (K : Type) [Field K] (s : Set (ι → ℤ)) :=
  Submodule.span K (integral K '' s)

theorem eval_of_generated {s : Set (ι → ℤ)} {l : ι → ℤ}
    (h : T ∈ generated K s) (hz : ∀ m ∈ s, pairZ l m = 0) : evalK l T = 0 := by
  unfold generated at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,hm,rfl⟩ := hx
    have he := congrArg (fun z : ℤ => (z : K)) (hz m hm)
    simpa [evalK,integral,pairZ] using he
  | zero => simp [evalK]
  | add x y _ _ hx hy =>
    simp only [evalK,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
    rw [hx,hy,add_zero]
  | smul a x _ hx =>
    simp only [evalK,Pi.smul_apply,smul_eq_mul,mul_left_comm (l _ : K) a,
      ← Finset.mul_sum] at *
    rw [hx,mul_zero]

theorem eval_of_test_span {s : Set (ι → ℤ)} {l : ι → ℤ}
    (h : liftZ l ∈ Submodule.span ℚ (liftZ '' s))
    (hz : ∀ v ∈ s, evalK v T = 0) [CharZero K] : evalK l T = 0 := by
  have H : ∀ x ∈ Submodule.span ℚ (liftZ '' s), ∑ i, (x i : K) * T i = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      simpa [liftZ,evalK] using hz v hv
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib,hx,hy,add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,← Finset.mul_sum,hx,mul_zero]
  simpa [liftZ,evalK] using H _ h

omit [Fintype ι] in
theorem generated_of_rat [CharZero K] {s : Set (ι → ℤ)} {m : ι → ℤ}
    (h : liftZ m ∈ Submodule.span ℚ (liftZ '' s)) : integral K m ∈ generated K s := by
  have H : ∀ x ∈ Submodule.span ℚ (liftZ '' s), (fun i => (x i : K)) ∈ generated K s := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      exact Submodule.subset_span ⟨v,hv,by ext i; simp [liftZ,integral]⟩
    | zero =>
      simpa [Pi.zero_def] using (generated K s).zero_mem
    | add x y _ _ hx hy =>
      simpa [Pi.add_def] using (generated K s).add_mem hx hy
    | smul a x _ hx =>
      simpa [Pi.smul_def] using (generated K s).smul_mem (a : K) hx
  unfold integral
  simpa [liftZ] using H _ h

variable [DecidableEq ι] [CharZero K]

def Certificate (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) (C : ℝ) (T : ι → K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (M : J → ι → ℤ) (a : J → K),
    Fintype.card J ≤ Fintype.card ι ∧ (∀ i, T i = ∑ j, a j * (M j i : K)) ∧
    ∀ j, Der (premises B F c C) (M j) 0

theorem certificate_iff :
    Recovers B F c C T ↔ Certificate B F c C T := by
  constructor
  · intro h
    obtain ⟨J,hJ,M,a,hc,he,ht⟩ := field_coordinates T
    exact ⟨J,hJ,M,a,hc,he,fun j => near_iff_der.mp fun l hl ha => ht l (h l hl ha) j⟩
  · rintro ⟨J,hJ,M,a,hc,he,ht⟩ l hl ha
    exact zero_of_coordinate_expansion he fun j => near_iff_der.mpr (ht j) l hl ha

theorem recover_via_span {s : Set (ι → ℤ)}
    (hp : ∀ m ∈ s, Der (premises B F c C) m 0)
    (hg : ∀ m, Der (premises B F c C) m 0 → liftZ m ∈ Submodule.span ℚ (liftZ '' s)) :
    Recovers B F c C T ↔ T ∈ generated K s := by
  constructor
  · intro h
    obtain ⟨J,hJ,M,a,_,he,ht⟩ := certificate_iff.mp h
    have eq : T = ∑ j, a j • integral K (M j) := by
      ext i
      simp [he,Finset.sum_apply,integral]
    rw [eq]
    exact Submodule.sum_mem _ fun j _ => (generated K s).smul_mem _ (generated_of_rat (hg _ (ht j)))
  · intro h l hl ha
    exact eval_of_generated h fun m hm => near_iff_der.mpr (hp m hm) l hl ha

variable {α β : Type} [Fintype α] [Fintype β] [Fintype κ]
  {D : κ → Matrix α β ℤ} {H : ℝ} {U : Matrix α β K}

def entries (U : Matrix α β K) : α × β → K := fun i => U i.1 i.2

omit [CharZero K] in
theorem field_pair (L : Matrix α β ℤ) :
    evalK (flat L) (entries U) = matrixPair L U := by
  simp [evalK,flat,entries,Fintype.sum_prod_type,matrixPair]

omit [CharZero K] in
theorem field_matrix_iff :
    NearMatrix H (offered D c C) U ↔ Recovers ⌊H⌋ (flat ∘ D) c C (entries U) := by
  constructor
  · intro h l hl ha
    let L : Matrix α β ℤ := Matrix.of (fun i j => l (i,j))
    have he : flat L = l := by funext i; rfl
    rw [← he, field_pair]
    apply h L ((height_iff H L).mp (he.symm ▸ hl))
    intro f hf
    obtain ⟨k,hk,rfl⟩ := mem_offered.mp hf
    rw [← matrix_pair_eq, he]
    exact kills_iff.mp ha k hk
  · intro h L hl ha
    rw [← field_pair]
    refine h (flat L) ((height_iff H L).mpr hl) (kills_iff.mpr ?_)
    intro k hk
    rw [Function.comp_apply,matrix_pair_eq]
    exact ha _ (mem_offered.mpr ⟨k,hk,rfl⟩)

variable [DecidableEq α] [DecidableEq β]

theorem near_matrix_certificate :
    NearMatrix H (offered D c C) U ↔ Certificate ⌊H⌋ (flat ∘ D) c C (entries U) :=
  field_matrix_iff.trans certificate_iff

/-- A finite upper proof plus one bounded test of the entire strictly cheaper prefix. -/
theorem least_matrix_certificate :
    IsLeast {p | ∃ G : Finset (Matrix α β ℤ), G ⊆ offered D c p ∧ NearMatrix H G U} C ↔
    Certificate ⌊H⌋ (flat ∘ D) c C (entries U) ∧
      ∃ L, BddMatrix H L ∧ matrixPair L U ≠ 0 ∧ ∀ k, c k < C → matrixPair L (D k) = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨G,hG,hu⟩ := h.1
    refine ⟨near_matrix_certificate.mp fun L hl ha => hu L hl fun f hf => ha f (hG hf),?_⟩
    let s := Finset.univ.filter (fun k => c k < C)
    obtain ⟨p,hp,hmax⟩ : ∃ p, p < C ∧ ∀ k, c k < C → c k ≤ p := by
      by_cases hs : s.Nonempty
      · obtain ⟨k,hk,hm⟩ := s.exists_max_image c hs
        exact ⟨c k,(Finset.mem_filter.mp hk).2,fun j hj =>
          hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
      obtain ⟨p,hp⟩ := exists_lt C
      exact ⟨p,hp,fun k hk => False.elim (hs ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩)⟩
    have hn : ¬ NearMatrix H (offered D c p) U := fun n =>
      (not_le.mpr hp) (h.2 ⟨_,Finset.Subset.refl _,n⟩)
    unfold NearMatrix at hn
    push Not at hn
    obtain ⟨L,hl,hk,ht⟩ := hn
    exact ⟨L,hl,ht,fun k hk' => hk _ (mem_offered.mpr ⟨k,hmax k hk',rfl⟩)⟩
  · rintro ⟨hu,L,hl,ht,hk⟩
    refine ⟨⟨_,Finset.Subset.refl _,near_matrix_certificate.mpr hu⟩,?_⟩
    rintro p ⟨G,hG,h⟩
    apply le_of_not_gt
    intro hp
    apply ht
    apply h L hl
    intro f hf
    obtain ⟨k,hh,rfl⟩ := mem_offered.mp (hG hf)
    exact hk k (hh.trans_lt hp)

end Nightfall.GLN.Price.Cuts
end

/-! ## Flag -/
/-! A single independent family realizes every subspace in a finite price flag. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem flag_card {G : Finset (ι → ℤ)}
    (h : LinearIndepOn ℚ liftZ (G : Set (ι → ℤ))) : G.card ≤ Fintype.card ι := by
  classical
  have hi : LinearIndependent ℚ (fun g : ↥G => liftZ g.val) := h
  rw [← Fintype.card_coe G, ← Module.finrank_fintype_fun_eq_card (R := ℚ) (η := ι),
    ← finrank_span_eq_card hi]
  exact Submodule.finrank_le _

/-- Among independent families for which every slice is already spanned or
contains the full family, take one of maximal size. If any slice fails,
a new element of the earliest failing slice preserves the invariant. -/
theorem flag_basis_independent (c : κ → ℝ) (P : ℝ → (ι → ℤ) → Prop)
    (mono : ∀ {C D m}, C ≤ D → P C m → P D m)
    (stable : ∀ {C D}, (∀ k, c k ≤ C ↔ c k ≤ D) → ∀ m, P C m ↔ P D m) :
    ∃ G : Finset (ι → ℤ), G.card ≤ Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (G : Set (ι → ℤ)) ∧
      (∀ g ∈ G, ∃ C, P C g) ∧
      ∀ C m, P C m → liftZ m ∈ Submodule.span ℚ (liftZ '' {g | g ∈ G ∧ P C g}) := by
  classical
  let full := fun (G : Finset (ι → ℤ)) (C : ℝ) =>
    ∀ m, P C m → liftZ m ∈ Submodule.span ℚ (liftZ '' {g | g ∈ G ∧ P C g})
  let good := fun (G : Finset (ι → ℤ)) =>
    LinearIndepOn ℚ liftZ (G : Set (ι → ℤ)) ∧
    (∀ g ∈ G, ∃ C, P C g) ∧ ∀ C, full G C ∨ ∀ g ∈ G, P C g
  let sizes := fun n : ℕ => ∃ G, good G ∧ G.card = n
  have hz : sizes 0 := by
    refine ⟨∅,⟨?_, by simp, fun _ => Or.inr (by simp)⟩,rfl⟩
    rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _
  obtain ⟨G,⟨hi,hp,hflag⟩,hsize⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (Fintype.card ι)) hz
  refine ⟨G,flag_card hi,hi,hp,?_⟩
  change ∀ C, full G C
  by_contra hbad
  let level := fun C : ℝ => Finset.univ.filter fun k => c k ≤ C
  let fails := fun n : ℕ => ∃ C, ¬full G C ∧ (level C).card = n
  have hfail : ∃ n, fails n := by
    obtain ⟨C,hC⟩ := not_forall.mp hbad
    exact ⟨_,C,hC,rfl⟩
  obtain ⟨C,hC,hmin⟩ := Nat.find_spec hfail
  have hall := (hflag C).resolve_left hC
  unfold full at hC
  push Not at hC
  obtain ⟨m,hm,hout⟩ := hC
  have hord : ∀ D, ¬full G D → P D m := by
    intro D hD
    rcases le_total C D with h | h
    · exact mono h hm
    have hsub : level D ⊆ level C := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩
    have hle : (level C).card ≤ (level D).card := by
      rw [hmin]
      exact Nat.find_min' hfail ⟨D,hD,rfl⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have hs (k : κ) : c k ≤ D ↔ c k ≤ C := by
      have : k ∈ level D ↔ k ∈ level C := by rw [heq]
      simpa [level] using this
    exact (stable hs m).mpr hm
  have hmout : liftZ m ∉ Submodule.span ℚ (liftZ '' (G : Set (ι → ℤ))) := by
    intro h
    apply hout
    refine Submodule.span_mono (Set.image_mono ?_) h
    exact fun g hg => ⟨hg,hall _ hg⟩
  have hmG : m ∉ G := fun h => hmout (Submodule.subset_span ⟨m,h,rfl⟩)
  have hnew : good (insert m G) := by
    refine ⟨?_,?_,?_⟩
    · rw [Finset.coe_insert]
      exact hi.insert hmout
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨C,hm⟩
      · exact hp _ hg
    · intro D
      by_cases hD : full G D
      · left
        intro x hx
        refine Submodule.span_mono (Set.image_mono ?_) (hD x hx)
        exact fun g hg => ⟨Finset.mem_insert_of_mem hg.1,hg.2⟩
      · right
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact hord D hD
        · exact (hflag D).resolve_left hD g hg
  have hmax := Nat.le_findGreatest (flag_card hnew.1)
    (show sizes (insert m G).card from ⟨_,hnew,rfl⟩)
  rw [Finset.card_insert_of_notMem hmG, ← hsize] at hmax
  omega

theorem flag_basis (c : κ → ℝ) (P : ℝ → (ι → ℤ) → Prop)
    (mono : ∀ {C D m}, C ≤ D → P C m → P D m)
    (stable : ∀ {C D}, (∀ k, c k ≤ C ↔ c k ≤ D) → ∀ m, P C m ↔ P D m) :
    ∃ G : Finset (ι → ℤ), G.card ≤ Fintype.card ι ∧
      (∀ g ∈ G, ∃ C, P C g) ∧
      ∀ C m, P C m → liftZ m ∈ Submodule.span ℚ (liftZ '' {g | g ∈ G ∧ P C g}) := by
  obtain ⟨G,hc,_,hℓ,hg⟩ := flag_basis_independent c P mono stable
  exact ⟨G,hc,hℓ,hg⟩

end Nightfall.GLN.Price.Cuts

/-! ## Birth -/
/-! Birth prices for monotone properties constant on each affordable pool. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι κ : Type} [Fintype κ]

/-- A single cap excludes every offer, even if the pool is empty. -/
theorem empty_cap (c : κ → ℝ) : ∃ D : ℝ, ∀ k, D < c k := by
  classical
  by_cases h : (Finset.univ : Finset κ).Nonempty
  · obtain ⟨k,_,hk⟩ := Finset.univ.exists_min_image c h
    obtain ⟨D,hD⟩ := exists_lt (c k)
    exact ⟨D,fun j => hD.trans_le (hk j (Finset.mem_univ _))⟩
  · exact ⟨0,fun j => False.elim (h ⟨j,Finset.mem_univ _⟩)⟩

/-- Each property that ever holds either holds with no offers at all
or starts at an attained quoted price, including ties. -/
theorem birth_prices (c : κ → ℝ) (P : ℝ → (ι → ℤ) → Prop)
    (mono : ∀ {C D m}, C ≤ D → P C m → P D m)
    (stable : ∀ {C D}, (∀ k, c k ≤ C ↔ c k ≤ D) → ∀ m, P C m ↔ P D m) :
    ∃ b : (ι → ℤ) → WithBot ℝ, ∀ m, (∃ C, P C m) →
      (b m = ⊥ ∨ ∃ k, b m = ↑(c k)) ∧ ∀ C : ℝ, (b m ≤ ↑C ↔ P C m) := by
  classical
  obtain ⟨D,hD⟩ := empty_cap c
  apply Classical.axiomOfChoice (β := fun _ : ι → ℤ => WithBot ℝ)
    (r := fun m b => (∃ C, P C m) → (b = ⊥ ∨ ∃ k, b = ↑(c k)) ∧
      ∀ C : ℝ, (b ≤ ↑C ↔ P C m))
  intro m
  by_cases hzero : P D m
  · refine ⟨⊥, fun _ => ⟨Or.inl rfl,fun C => ⟨fun _ => ?_,fun _ => bot_le⟩⟩⟩
    rcases le_total D C with h | h
    · exact mono h hzero
    exact (stable (fun k => iff_of_false (not_le.mpr (hD k))
      (not_le.mpr (h.trans_lt (hD k)))) m).mp hzero
  by_cases hsome : ∃ C, P C m
  case neg => exact ⟨(↑(0 : ℝ) : WithBot ℝ),fun h => False.elim (hsome h)⟩
  have snap (C : ℝ) (hC : P C m) : ∃ k, c k ≤ C ∧ P (c k) m := by
    let s := Finset.univ.filter (fun k => c k ≤ C)
    have hs : s.Nonempty := by
      by_contra h
      have he (k : κ) : c k ≤ C ↔ c k ≤ D :=
        iff_of_false (fun hle => h ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩⟩)
          (not_le.mpr (hD k))
      exact hzero ((stable he m).mp hC)
    obtain ⟨k,hk,hm⟩ := s.exists_max_image c hs
    have hkc := (Finset.mem_filter.mp hk).2
    have he (j : κ) : c j ≤ C ↔ c j ≤ c k :=
      ⟨fun hj => hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),fun hj => hj.trans hkc⟩
    exact ⟨k,hkc,(stable he m).mp hC⟩
  let accepted := Finset.univ.filter (fun k => P (c k) m)
  have hne : accepted.Nonempty := by
    obtain ⟨C,hC⟩ := hsome
    obtain ⟨k,_,hk⟩ := snap C hC
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨k,hk,hkm⟩ := accepted.exists_min_image c hne
  refine ⟨↑(c k),fun _ => ⟨Or.inr ⟨k,rfl⟩,fun C => ?_⟩⟩
  rw [WithBot.coe_le_coe]
  refine ⟨fun h => mono h (Finset.mem_filter.mp hk).2,fun h => ?_⟩
  obtain ⟨j,hj,hjm⟩ := snap C h
  exact (hkm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjm⟩)).trans hj

omit [Fintype κ] in
/-- For every realized vector the bottom label means that the property
already holds at any cap admitting no offer. -/
theorem birth_bottom_iff (c : κ → ℝ) (P : ℝ → (ι → ℤ) → Prop)
    {m : ι → ℤ} {b : WithBot ℝ}
    (hlabel : b = ⊥ ∨ ∃ k, b = ↑(c k)) (hb : ∀ C : ℝ, b ≤ ↑C ↔ P C m)
    {D : ℝ} (hD : ∀ k, D < c k) : b = ⊥ ↔ P D m := by
  rw [← hb]
  constructor
  · rintro rfl
    exact bot_le
  · intro h
    rcases hlabel with hbot | ⟨k,hk⟩
    · exact hbot
    · rw [hk,WithBot.coe_le_coe] at h
      exact False.elim ((not_le.mpr (hD k)) h)

end Nightfall.GLN.Price.Cuts

/-! ## Primal -/
/-! An independent family of integer proofs for all targets and prices. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The one proof needed at the label. The bottom label uses only the box. -/
def AtPrice (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) (b : WithBot ℝ) (g : ι → ℤ) : Prop :=
  (b = ⊥ ∧ Der (premises B (fun _ : Empty => (0 : ι → ℤ)) (fun _ => (0 : ℝ)) 0) g 0) ∨
  ∃ k, b = ↑(c k) ∧ Der (premises B F c (c k)) g 0

theorem simultaneous_proofs (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ (G : Finset (ι → ℤ)) (b : (ι → ℤ) → WithBot ℝ), G.card ≤ Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (G : Set (ι → ℤ)) ∧
      (∀ g ∈ G, AtPrice B F c (b g) g) ∧
      (∀ g ∈ G, ∀ C : ℝ, b g ≤ ↑C ↔ Der (premises B F c C) g 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (T : ι → K) (C : ℝ),
        Recovers B F c C T ↔ T ∈ generated K {g | g ∈ G ∧ b g ≤ ↑C} := by
  let P := fun (C : ℝ) (m : ι → ℤ) => Der (premises B F c C) m 0
  have mono : ∀ {C D m}, C ≤ D → P C m → P D m := by
    intro C D m h hm
    refine bind hm ?_
    rintro f n (hs|⟨hn,k,hk,hf⟩)
    · exact .hyp (.inl hs)
    · exact .hyp (.inr ⟨hn,k,hk.trans h,hf⟩)
  have stable : ∀ {C D : ℝ}, (∀ k, c k ≤ C ↔ c k ≤ D) → ∀ m, P C m ↔ P D m := by
    intro C D he m
    have h : premises B F c C = premises B F c D := by
      funext f n
      simp only [premises,he]
    unfold P
    rw [h]
  obtain ⟨G,hc,hi,hp,hg⟩ := flag_basis_independent c P mono stable
  obtain ⟨b,hb⟩ := birth_prices c P mono stable
  have ht := fun g h => hb g (hp g h)
  refine ⟨G,b,hc,hi,?_,fun g h => (ht g h).2,?_⟩
  · intro g h
    rcases (ht g h).1 with he|⟨k,hk⟩
    · obtain ⟨D,hD⟩ := empty_cap c
      have hd := ((ht g h).2 D).mp (he.le.trans bot_le)
      refine Or.inl ⟨he,bind hd ?_⟩
      rintro f n (hs|⟨_,k,hk,_⟩)
      · exact .hyp (.inl hs)
      · exact False.elim ((not_le.mpr (hD k)) hk)
    · exact Or.inr ⟨k,hk,((ht g h).2 (c k)).mp hk.le⟩
  · intro K _ _ T C
    apply recover_via_span
    · exact fun m hm => ((ht m hm.1).2 C).mp hm.2
    · intro m hm
      refine Submodule.span_mono (Set.image_mono ?_) (hg C m hm)
      exact fun g h => ⟨h.1,((ht g h.1).2 C).mpr h.2⟩

end Nightfall.GLN.Price.Cuts

/-! ## Dual -/
/-! A fixed set of integer tests for the whole price curve. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A reversed strict price prefix is a weak prefix on the original scale.
The endpoint can move in a gap because the offer list is finite. -/
theorem reverse_level (c : κ → ℝ) (C : ℝ) :
    ∃ D : ℝ, ∀ k, D < -c k ↔ c k ≤ C := by
  classical
  let s := Finset.univ.filter (fun k => C < c k)
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj,hm⟩ := s.exists_min_image c hs
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨-c j,fun k => ?_⟩
    rw [neg_lt_neg_iff]
    exact ⟨fun h => le_of_not_gt (fun ht =>
      (not_le.mpr h) (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))),
      fun h => h.trans_lt hj'⟩
  · refine ⟨-(C+1),fun k => ?_⟩
    have h : c k ≤ C := le_of_not_gt fun ht => hs ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    exact ⟨fun _ => h,fun _ => by linarith⟩

theorem test_basis (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L : Finset (ι → ℤ), L.card ≤ Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)) ∧ (∀ l ∈ L, Height (B : ℚ) l) ∧
      ∀ C l, Height (B : ℚ) l → Kills l (Pool F c C) →
        liftZ l ∈ Submodule.span ℚ (liftZ '' {v | v ∈ L ∧ Kills v (Pool F c C)}) := by
  let P := fun (D : ℝ) (l : ι → ℤ) =>
    Height (B : ℚ) l ∧ ∀ k, D < -c k → pairZ l (F k) = 0
  have mono : ∀ {C D l}, C ≤ D → P C l → P D l :=
    fun h hl => ⟨hl.1,fun k hk => hl.2 k (h.trans_lt hk)⟩
  have stable : ∀ {C D : ℝ}, (∀ k, -c k ≤ C ↔ -c k ≤ D) → ∀ l, P C l ↔ P D l := by
    intro C D he l
    have he' (k : κ) : C < -c k ↔ D < -c k := by
      rw [← not_le,← not_le,he k]
    simp only [P,he']
  obtain ⟨L,hc,hi,hh,hg⟩ := flag_basis_independent (fun k => -c k) P mono stable
  have hL : ∀ l ∈ L, Height (B : ℚ) l := by
    intro l hl
    obtain ⟨_,h⟩ := hh l hl
    exact h.1
  refine ⟨L,hc,hi,hL,?_⟩
  intro C l hl ha
  obtain ⟨D,hD⟩ := reverse_level c C
  have he (v : ι → ℤ) : P D v ↔ Height (B : ℚ) v ∧ Kills v (Pool F c C) := by
    simp only [P,hD,kills_iff]
  refine Submodule.span_mono (Set.image_mono ?_) (hg D l ((he l).mpr ⟨hl,ha⟩))
  exact fun v hv => ⟨hv.1,((he v).mp hv.2).2⟩

/-- All targets in all characteristic-zero fields share the very same test panel. -/
theorem simultaneous_tests (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L : Finset (ι → ℤ), L.card ≤ Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)) ∧ (∀ l ∈ L, Height (B : ℚ) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (T : ι → K) (C : ℝ),
        Recovers B F c C T ↔ ∀ l ∈ L, evalK l T ≠ 0 → ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0 := by
  obtain ⟨L,hc,hi,hl,hg⟩ := test_basis B F c
  refine ⟨L,hc,hi,hl,?_⟩
  intro K _ _ T C
  constructor
  · intro h l hh hn
    by_contra he
    apply hn
    exact h l (hl l hh) (kills_iff.mpr fun k hk =>
      Classical.byContradiction fun hd => he ⟨k,hk,hd⟩)
  · intro h l hh ha
    apply eval_of_test_span (hg C l hh ha)
    intro v hv
    by_contra hn
    obtain ⟨k,hk,hd⟩ := h v hv.1 hn
    exact hd (kills_iff.mp hv.2 k hk)

end Nightfall.GLN.Price.Cuts

/-! ## Sharp -/
/-! The simultaneous panel bound is optimal already on rational targets. -/
namespace Nightfall.GLN.Price.Cuts
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- At an empty cap each coordinate is tested independently. Hence even a panel
of unrestricted integral tests must separate all rational vectors. -/
theorem panel_lower_bound {B : ℤ} (hB : 1 ≤ B) (F : κ → ι → ℤ) (c : κ → ℝ)
    (L : Finset (ι → ℤ))
    (h : ∀ (T : ι → ℚ) (C : ℝ), Recovers B F c C T ↔
      ∀ l ∈ L, evalK l T ≠ 0 → ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0) :
    Fintype.card ι ≤ L.card := by
  classical
  obtain ⟨D,hD⟩ := empty_cap c
  let E : (ι → ℚ) →ₗ[ℚ] (↥L → ℚ) :=
    { toFun := fun T l => evalK l.val T
      map_add' := by
        intro x y
        funext l
        simp [evalK,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext l
        simp [evalK,Finset.mul_sum,mul_left_comm] }
  have hi : Function.Injective E := by
    intro X Y he
    have hz : E (X - Y) = 0 := by rw [map_sub,he,sub_self]
    have hr : Recovers B F c D (X - Y) := by
      apply (h _ _).mpr
      intro l hl hn
      exact False.elim (hn (congrFun hz (⟨l,hl⟩ : ↥L)))
    apply sub_eq_zero.mp
    funext i
    have hu : Height (B : ℚ) (unitV i) := by
      have hb : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
      intro j
      by_cases hij : i = j
      · simpa [unitV,hij] using hb
      · simpa [unitV,hij] using (zero_le_one.trans hb)
    have hk : Kills (unitV i) (Pool F c D) :=
      kills_iff.mpr fun k hk => False.elim ((not_le.mpr (hD k)) hk)
    simpa [evalK,unitV] using hr (unitV i) hu hk
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- One optimal panel works simultaneously over all characteristic-zero fields. -/
theorem simultaneous_tests_sharp {B : ℤ} (hB : 1 ≤ B) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L : Finset (ι → ℤ), L.card = Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)) ∧ (∀ l ∈ L, Height (B : ℚ) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (T : ι → K) (C : ℝ),
        Recovers B F c C T ↔ ∀ l ∈ L, evalK l T ≠ 0 → ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0 := by
  obtain ⟨L,hL,hi,hh,he⟩ := simultaneous_tests B F c
  exact ⟨L,le_antisymm hL (panel_lower_bound hB F c L (he ℚ)),hi,hh,he⟩

end Nightfall.GLN.Price.Cuts

/-! ## Threshold -/
/-! The cheapest witness that detects one integral test. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- An undetected test has price infinity, including for an empty dictionary. -/
def hitPrice (F : κ → ι → ℤ) (c : κ → ℝ) (l : ι → ℤ) : WithTop ℝ :=
  (Finset.univ.filter fun k => pairZ l (F k) ≠ 0).inf fun k => (c k : WithTop ℝ)

variable {F : κ → ι → ℤ} {c : κ → ℝ} {l : ι → ℤ} {C : ℝ}

theorem hitPrice_le_iff :
    hitPrice F c l ≤ ↑C ↔ ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0 := by
  rw [hitPrice, Finset.inf_le_iff (WithTop.coe_lt_top C)]
  simp [and_comm]

theorem hitPrice_eq_top_iff :
    hitPrice F c l = ⊤ ↔ ∀ k, pairZ l (F k) = 0 := by
  rw [hitPrice, Finset.inf_eq_top_iff]
  simp

end Nightfall.GLN.Price.Cuts

/-! ## Cost -/
/-! The maximum of first detecting prices, including both possible infinities. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K]

abbrev PriceLine := WithBot (WithTop ℝ)

def quote (C : ℝ) : PriceLine := ↑(C : WithTop ℝ)

def panelPrice (L : Finset (ι → ℤ)) (F : κ → ι → ℤ) (c : κ → ℝ) (T : ι → K) :
    PriceLine := by
  classical
  exact L.sup fun l => if evalK l T ≠ 0 then (↑(hitPrice F c l) : PriceLine) else ⊥

theorem panelPrice_le {L : Finset (ι → ℤ)} {F : κ → ι → ℤ} {c : κ → ℝ}
    {T : ι → K} {C : ℝ} :
    panelPrice L F c T ≤ quote C ↔
    ∀ l ∈ L, evalK l T ≠ 0 → ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0 := by
  classical
  rw [panelPrice, Finset.sup_le_iff]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  by_cases h : evalK l T ≠ 0
  · rw [ite_eq_left h,quote,WithBot.coe_le_coe,hitPrice_le_iff]
    simp [h]
  · simp [h]

theorem quote_le_iff {x y : ℝ} : quote x ≤ quote y ↔ x ≤ y := by
  rw [quote,quote,WithBot.coe_le_coe,WithTop.coe_le_coe]

theorem real_least_iff {p : PriceLine} {C : ℝ} :
    IsLeast {D : ℝ | p ≤ quote D} C ↔ p = quote C := by
  constructor
  · intro h
    induction p using WithBot.recBotCoe with
    | bot =>
      obtain ⟨D,hD⟩ := exists_lt C
      exact False.elim ((not_le.mpr hD) (h.2 (show (⊥ : PriceLine) ≤ quote D from bot_le)))
    | coe u =>
      induction u using WithTop.recTopCoe with
      | top =>
        have hh : (↑(⊤ : WithTop ℝ) : PriceLine) ≤ quote C := h.1
        rw [quote,WithBot.coe_le_coe] at hh
        exact False.elim ((not_le.mpr (WithTop.coe_lt_top C)) hh)
      | coe v =>
        have hv : C ≤ v := h.2 (show quote v ≤ quote v from le_rfl)
        exact le_antisymm h.1 (quote_le_iff.mpr hv)
  · rintro rfl
    exact ⟨show quote C ≤ quote C from le_rfl,fun _ h => quote_le_iff.mp h⟩

theorem price_panel (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L : Finset (ι → ℤ), L.card ≤ Fintype.card ι ∧
      LinearIndepOn ℚ liftZ (L : Set (ι → ℤ)) ∧ (∀ l ∈ L, Height (B : ℚ) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (T : ι → K) (C : ℝ),
        Recovers B F c C T ↔ panelPrice L F c T ≤ quote C := by
  obtain ⟨L,hc,hi,hl,hh⟩ := simultaneous_tests B F c
  exact ⟨L,hc,hi,hl,fun K _ _ T C => (hh K T C).trans panelPrice_le.symm⟩

end Nightfall.GLN.Price.Cuts
end

/-! ## Biorthogonal -/
/-! Integral targets isolating individual tests in a full panel. -/
namespace Nightfall.GLN.Price.Cuts

/-- Each coordinate functional of the rational basis has an integral witness
with the same zero pattern on the panel. No unimodularity assumption is needed. -/
theorem integral_dual {ι : Type} [Fintype ι] (L : Finset (ι → ℤ))
    (hc : L.card = Fintype.card ι) (hi : LinearIndepOn ℚ liftZ (L : Set (ι → ℤ))) :
    ∃ G : (ι → ℤ) → (ι → ℤ), ∀ l ∈ L, ∀ v ∈ L, pairZ v (G l) ≠ 0 ↔ v = l := by
  classical
  let f : ↥L → ι → ℚ := fun l => liftZ l.val
  have hf : LinearIndependent ℚ f := hi
  have hd : Fintype.card ↥L = Module.finrank ℚ (ι → ℚ) := by
    rw [Fintype.card_coe,Module.finrank_fintype_fun_eq_card,hc]
  let b := basisOfLinearIndependentOfCardEqFinrank' f hf hd
  have hb (v : ↥L) : b v = liftZ v.val :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' f hf hd) v
  apply Classical.axiomOfChoice (β := fun _ : ι → ℤ => ι → ℤ)
    (r := fun l g => l ∈ L → ∀ v ∈ L, pairZ v g ≠ 0 ↔ v = l)
  intro l
  by_cases hl : l ∈ L
  case neg => exact ⟨0,fun h => False.elim (hl h)⟩
  let u : ↥L := ⟨l,hl⟩
  let T := fun i => b.coord u (Pi.basisFun ℚ ι i)
  have hT (v : ↥L) : evalK v.val T ≠ 0 ↔ v = u := by
    have e := congrArg (b.coord u) ((Pi.basisFun ℚ ι).sum_repr (liftZ v.val))
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at e
    change evalK v.val T = b.coord u (liftZ v.val) at e
    rw [e,← hb v,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    simp
  obtain ⟨J,hJ,M,_,_,_,he⟩ := field_coordinates_iff T
  have hn : ¬ ∀ j, pairZ l (M j) = 0 :=
    fun hz => (hT u).mpr rfl ((he l).mpr hz)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  refine ⟨M j,fun _ v hv => ⟨fun h => ?_,fun h => h.symm ▸ hj⟩⟩
  have hv' : evalK v T ≠ 0 := fun hz => h ((he v).mp hz j)
  exact congrArg Subtype.val ((hT ⟨v,hv⟩).mp hv')

end Nightfall.GLN.Price.Cuts

/-! ## Expand -/
/-! Explicit reconstruction from a square biorthogonal system. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]

/-- The diagonal pairings may have arbitrary nonzero integer values. -/
theorem panel_formula (L : Finset (ι → ℤ)) (G : (ι → ℤ) → (ι → ℤ))
    (hc : L.card = Fintype.card ι)
    (hd : ∀ l ∈ L, ∀ v ∈ L, pairZ v (G l) ≠ 0 ↔ v = l) (T : ι → K) :
    T = ∑ l : ↥L, (evalK l T / (pairZ l (G l) : K)) • integral K (G l) := by
  classical
  let E : (ι → K) →ₗ[K] (↥L → K) :=
    { toFun := fun t l => evalK l t
      map_add' := by
        intro t u
        ext l
        simp [evalK, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a t
        ext l
        simp [evalK, Finset.mul_sum, mul_left_comm _ a] }
  have he (l v : ↥L) : E (integral K (G l)) v = (pairZ v (G l) : K) := by
    simp [E, evalK, integral, pairZ]
  have hr (y : ↥L → K) :
      E (∑ l : ↥L, (y l / (pairZ l (G l) : K)) • integral K (G l)) = y := by
    ext v
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [map_smul, Pi.smul_apply, he, smul_eq_mul, div_mul_cancel₀]
      exact Int.cast_ne_zero.mpr ((hd v v.2 v v.2).mpr rfl)
    · intro l _ hne
      have hz : pairZ v (G l) = 0 := by
        by_contra hn
        exact hne (Subtype.ext ((hd l l.2 v v.2).mp hn).symm)
      rw [map_smul, Pi.smul_apply, he, hz, Int.cast_zero, smul_zero]
  have hdim : Module.finrank K (ι → K) = Module.finrank K (↥L → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, hc]
  have hi : Function.Injective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr fun y => ⟨_, hr y⟩
  exact hi (hr (E T)).symm

/-- Only the witnesses detected by a nonzero coordinate are needed. -/
theorem panel_expansion (L : Finset (ι → ℤ)) (G : (ι → ℤ) → (ι → ℤ))
    (hc : L.card = Fintype.card ι)
    (hd : ∀ l ∈ L, ∀ v ∈ L, pairZ v (G l) ≠ 0 ↔ v = l) (T : ι → K) :
    T ∈ generated K (G '' {l | l ∈ L ∧ evalK l T ≠ 0}) := by
  conv => rhs; rw [panel_formula L G hc hd T]
  apply Submodule.sum_mem
  intro l _
  by_cases h : evalK l T = 0
  · rw [h, zero_div, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨G l, ⟨l, ⟨l.2, h⟩, rfl⟩, rfl⟩

end Nightfall.GLN.Price.Cuts

/-! ## Matched -/
/-! Paired certificates. Their validation conditions contain no recovery oracle. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {B : ℤ} {F : κ → ι → ℤ} {c : κ → ℝ}
  {L : Finset (ι → ℤ)} {G : (ι → ℤ) → ι → ℤ}

/-- Each bounded row is paired with an integral direction. Only finite labels
require a derivation, at most one per row across the entire price range. -/
structure Paired (B : ℤ) (F : κ → ι → ℤ) (c : κ → ℝ)
    (L : Finset (ι → ℤ)) (G : (ι → ℤ) → ι → ℤ) : Prop where
  size : L.card = Fintype.card ι
  bounded : ∀ l ∈ L, Height (B : ℚ) l
  diagonal : ∀ l ∈ L, ∀ v ∈ L, pairZ v (G l) ≠ 0 ↔ v = l
  proofs : ∀ l ∈ L, hitPrice F c l = ⊤ ∨
    ∃ p : ℝ, hitPrice F c l = ↑p ∧ Der (premises B F c p) (G l) 0

/-- Existence uses an adapted test basis. Validation below needs only the
displayed paired certificate, with no condition about other tests. -/
theorem paired_exists (hB : 1 ≤ B) (F : κ → ι → ℤ) (c : κ → ℝ) :
    ∃ L G, Paired B F c L G := by
  obtain ⟨L,hc,hi,hl,hh⟩ := simultaneous_tests_sharp hB F c
  obtain ⟨G,hd⟩ := integral_dual L hc hi
  refine ⟨L,G,hc,hl,hd,?_⟩
  intro l h
  by_cases ht : hitPrice F c l = ⊤
  · exact Or.inl ht
  obtain ⟨p,hp⟩ : ∃ p : ℝ, hitPrice F c l = ↑p := by
    generalize hitPrice F c l = q at *
    cases q with
    | top => contradiction
    | coe p => exact ⟨p,rfl⟩
  refine Or.inr ⟨p,hp,near_iff_der.mp ?_⟩
  have hr : Recovers B F c p (liftZ (G l)) := by
    apply (hh ℚ _ _).mpr
    intro v hv hn
    have he : (pairZ v (G l) : ℚ) ≠ 0 := by simpa [evalK,liftZ,pairZ] using hn
    have hv' := (hd l h v hv).mp (by exact_mod_cast he)
    subst v
    exact hitPrice_le_iff.mp hp.le
  intro x hx ha
  have he : (pairZ x (G l) : ℚ) = 0 := by simpa [evalK,liftZ,pairZ] using hr x hx ha
  exact_mod_cast he

variable {K : Type} [Field K] [CharZero K] {T : ι → K} {C : ℝ}

theorem Paired.derive (a : Paired B F c L G) {l : ι → ℤ} (hl : l ∈ L)
    (hc : hitPrice F c l ≤ ↑C) : Der (premises B F c C) (G l) 0 := by
  rcases a.proofs l hl with ht|⟨p,hp,h⟩
  · rw [ht] at hc
    exact False.elim ((not_le.mpr (WithTop.coe_lt_top C)) hc)
  rw [hp,WithTop.coe_le_coe] at hc
  refine bind h ?_
  rintro f n (hs|⟨hn,k,hk,hf⟩)
  · exact .hyp (.inl hs)
  · exact .hyp (.inr ⟨hn,k,hk.trans hc,hf⟩)

theorem Paired.price_iff_span (a : Paired B F c L G) :
    panelPrice L F c T ≤ quote C ↔
    T ∈ generated K (G '' {l | l ∈ L ∧ hitPrice F c l ≤ ↑C}) := by
  constructor
  · intro h
    refine Submodule.span_mono (Set.image_mono (Set.image_mono ?_))
      (panel_expansion L G a.size a.diagonal T)
    exact fun l hl => ⟨hl.1,hitPrice_le_iff.mpr (panelPrice_le.mp h l hl.1 hl.2)⟩
  · intro h
    apply panelPrice_le.mpr
    intro l hl hn
    apply hitPrice_le_iff.mp
    by_contra hp
    apply hn
    refine eval_of_generated h ?_
    rintro _ ⟨v,hv,rfl⟩
    by_contra hx
    have he := (a.diagonal v hv.1 l hl).mp hx
    exact hp (he.symm ▸ hv.2)

theorem Paired.price_iff (a : Paired B F c L G) :
    Recovers B F c C T ↔ panelPrice L F c T ≤ quote C := by
  constructor
  · intro h
    apply panelPrice_le.mpr
    intro l hl hn
    by_contra he
    exact hn (h l (a.bounded l hl) (kills_iff.mpr fun k hk =>
      Classical.byContradiction fun hd => he ⟨k,hk,hd⟩))
  · intro h l hl ha
    refine eval_of_generated (a.price_iff_span.mp h) ?_
    rintro _ ⟨v,hv,rfl⟩
    exact near_iff_der.mpr (a.derive hv.1 hv.2) l hl ha

theorem Paired.direction_price (a : Paired B F c L G) {l : ι → ℤ} (hl : l ∈ L) :
    Der (premises B F c C) (G l) 0 ↔ hitPrice F c l ≤ ↑C := by
  refine ⟨fun h => ?_,a.derive hl⟩
  by_contra hn
  have hk : Kills l (Pool F c C) := kills_iff.mpr fun k hk =>
    Classical.byContradiction fun hd => hn (hitPrice_le_iff.mpr ⟨k,hk,hd⟩)
  exact (a.diagonal l hl l hl).mpr rfl (near_iff_der.mpr h l (a.bounded l hl) hk)

end Nightfall.GLN.Price.Cuts
end

/-! ## Uniform -/
/-! Uniform GLN matrix recovery and exact dictionary prices. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  [DecidableEq α] [DecidableEq β] {D : κ → Matrix α β ℤ} {c : κ → ℝ}
  {H : ℝ} {L : Finset (α × β → ℤ)} {G : (α × β → ℤ) → α × β → ℤ}

/-- The data precede the field, target, and price quantifiers. -/
theorem universal_matrix_price (hH : 1 ≤ H) (D : κ → Matrix α β ℤ) (c : κ → ℝ) :
    ∃ L G, Paired ⌊H⌋ (flat ∘ D) c L G ∧
      ∀ (K : Type) [Field K] [CharZero K] (U : Matrix α β K) (C : ℝ),
        (NearMatrix H (offered D c C) U ↔
          panelPrice L (flat ∘ D) c (entries U) ≤ quote C) ∧
        (NearMatrix H (offered D c C) U ↔ entries U ∈
          generated K (G '' {l | l ∈ L ∧ hitPrice (flat ∘ D) c l ≤ ↑C})) := by
  have hb : 1 ≤ ⌊H⌋ := Int.le_floor.mpr (by simpa using hH)
  obtain ⟨L,G,a⟩ := paired_exists hb (flat ∘ D) c
  refine ⟨L,G,a,?_⟩
  intro K _ _ U C
  exact ⟨field_matrix_iff.trans a.price_iff,
    field_matrix_iff.trans (a.price_iff.trans a.price_iff_span)⟩

variable {K : Type} [Field K] [CharZero K] {U : Matrix α β K} {C : ℝ}

theorem Paired.dictionary (a : Paired ⌊H⌋ (flat ∘ D) c L G) :
    (∃ W : Finset (Matrix α β ℤ), W ⊆ offered D c C ∧ NearMatrix H W U) ↔
    panelPrice L (flat ∘ D) c (entries U) ≤ quote C := by
  rw [← a.price_iff,← field_matrix_iff]
  constructor
  · rintro ⟨W,hW,h⟩ l hl ha
    exact h l hl (fun f hf => ha f (hW hf))
  · exact fun h => ⟨_,Finset.Subset.refl _,h⟩

theorem Paired.least_dictionary (a : Paired ⌊H⌋ (flat ∘ D) c L G) :
    IsLeast {p | ∃ W : Finset (Matrix α β ℤ), W ⊆ offered D c p ∧ NearMatrix H W U} C ↔
    panelPrice L (flat ∘ D) c (entries U) = quote C := by
  simp_rw [a.dictionary]
  exact real_least_iff

end Nightfall.GLN.Price.Cuts
end

/-! ## Offers -/
/-! Simultaneous sparsification of the actual offer list. -/
namespace Nightfall.GLN.Price.Cuts
variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]

private theorem swap_pair (v w : α × β → ℤ) :
    evalK v (liftZ w) = (pairZ w v : ℚ) := by simp [evalK,liftZ,pairZ,mul_comm]

/-- One subset of the original matrices works at every cap and every height.
Only the order of the offer prices and the rational spans enter the choice. -/
theorem sparse_offers (D : κ → Matrix α β ℤ) (c : κ → ℝ) :
    ∃ W : Finset (Matrix α β ℤ), W.card ≤ Fintype.card (α × β) ∧
      (∀ f ∈ W, ∃ k, D k = f) ∧
      ∀ (K : Type) [CommRing K] (U : Matrix α β K) (H C : ℝ),
        NearMatrix H (offered D c C) U ↔ NearMatrix H (W ∩ offered D c C) U := by
  classical
  let P := fun (C : ℝ) (v : α × β → ℤ) => ∃ k, c k ≤ C ∧ flat (D k) = v
  have mono : ∀ {C E v}, C ≤ E → P C v → P E v := by
    rintro C E v h ⟨k,hk,he⟩
    exact ⟨k,hk.trans h,he⟩
  have stable : ∀ {C E}, (∀ k, c k ≤ C ↔ c k ≤ E) → ∀ v, P C v ↔ P E v := by
    intro C E h v
    simp only [P,h]
  obtain ⟨G,hc,hp,hg⟩ := flag_basis c P mono stable
  let mat := fun (g : α × β → ℤ) => Matrix.of fun i j => g (i,j)
  have inv (m : Matrix α β ℤ) : mat (flat m) = m := rfl
  refine ⟨G.image mat,Finset.card_image_le.trans hc,?_,?_⟩
  · intro f hf
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_,k,_,rfl⟩ := hp v hv
    exact ⟨k,rfl⟩
  intro K _ U H C
  constructor
  · intro h l hl ha
    apply h l hl
    intro f hf
    obtain ⟨k,hk,rfl⟩ := mem_offered.mp hf
    rw [← matrix_pair_eq]
    have hv : evalK (flat (D k)) (liftZ (flat l)) = 0 := by
      apply eval_of_test_span (hg C _ ⟨k,hk,rfl⟩)
      rintro v ⟨hv,j,hj,rfl⟩
      rw [swap_pair,matrix_pair_eq]
      exact_mod_cast ha (D j) (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨_,hv,inv _⟩,mem_offered.mpr ⟨j,hj,rfl⟩⟩)
    rw [swap_pair] at hv
    exact_mod_cast hv
  · intro h l hl ha
    exact h l hl fun f hf => ha f (Finset.mem_inter.mp hf).2

end Nightfall.GLN.Price.Cuts

/-! ## Replication -/
/-! Direct sums of finite price problems. The finite bounds are shared across
all blocks, while the ordinary masses add. -/
noncomputable section
namespace Nightfall.GLN.Price.Blocks

variable {ι κ : Type}

/-- Rational subspaces may be chosen separately on each block. -/
def direct (A : κ → Submodule ℚ (ι → ℚ)) : Submodule ℚ (κ × ι → ℚ) where
  carrier := {x | ∀ j, (fun i => x (j,i)) ∈ A j}
  zero_mem' := fun j => (A j).zero_mem
  add_mem' := fun hx hy j => (A j).add_mem (hx j) (hy j)
  smul_mem' := fun a _ hx j => (A j).smul_mem a (hx j)

def blocks (κ : Type) (A : Submodule ℚ (ι → ℚ)) : Submodule ℚ (κ × ι → ℚ) :=
  direct (fun _ => A)

def repeated (κ : Type) {R : Type} (x : ι → R) : κ × ι → R := fun ji => x ji.2

def cut {R : Type} (x : κ × ι → R) (j : κ) : ι → R := fun i => x (j,i)

@[simp] theorem cut_repeated {R : Type} (x : ι → R) (j : κ) :
    cut (repeated κ x) j = x := rfl

variable {A : κ → Submodule ℚ (ι → ℚ)} {M : κ × ι → ℤ}
  {B : ℚ} {S : Finset ℕ} {t : ℕ → ℚ}

theorem mem_iff {x : κ × ι → ℚ} : x ∈ direct A ↔ ∀ j, cut x j ∈ A j := Iff.rfl

theorem bound_cut (ht : FiniteBounds S (direct A) M t) (j : κ) :
    FiniteBounds S (A j) (cut M j) t := by
  intro p hp
  obtain ⟨hp0,r,hr,hb⟩ := ht p hp
  exact ⟨hp0, cut r j, mem_iff.mp hr j, fun i => hb (j,i)⟩

theorem bound_repeat {U : Submodule ℚ (ι → ℚ)} {m : ι → ℤ}
    (ht : FiniteBounds S U m t) :
    FiniteBounds S (blocks κ U) (repeated κ m) t := by
  intro p hp
  obtain ⟨hp0,r,hr,hb⟩ := ht p hp
  exact ⟨hp0,repeated κ r,mem_iff.mpr (fun _ => hr),fun ji => hb ji.2⟩

/-- Replication preserves all admissible divisors individually, with no
primality, positivity or support conditions needed here. -/
theorem divisor_repeat_iff [Nonempty κ] {U : Submodule ℚ (ι → ℚ)} {m : ι → ℤ} (g : ℤ) :
    (∃ z, liftZ (repeated κ m) - (g : ℚ) • liftZ z ∈ blocks κ U) ↔
    (∃ z, liftZ m - (g : ℚ) • liftZ z ∈ U) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨j⟩ := ‹Nonempty κ›
    exact ⟨cut z j,mem_iff.mp hz j⟩
  · rintro ⟨z,hz⟩
    exact ⟨repeated κ z,mem_iff.mpr (fun _ => hz)⟩

variable [Fintype ι] [Fintype κ]

theorem mass_direct (x : κ × ι → ℚ) : mass x = ∑ j : κ, mass (cut x j) := by
  simp only [mass, Fintype.sum_prod_type, cut]

/-- The ordinary residual minimum adds over copies. -/
theorem min_mass_repeat {U : Submodule ℚ (ι → ℚ)} {m : ι → ℤ} {v : ℚ}
    (hm : IsLeast {q | ∃ r, liftZ m - r ∈ U ∧ q = mass r} v) :
    IsLeast {q | ∃ r, liftZ (repeated κ m) - r ∈ blocks κ U ∧ q = mass r}
      ((Fintype.card κ : ℚ) * v) := by
  constructor
  · obtain ⟨r,hr,he⟩ := hm.1
    refine ⟨repeated κ r,mem_iff.mpr (fun _ => hr),?_⟩
    rw [mass_direct,he]
    simp
  · rintro _ ⟨x,hx,rfl⟩
    have h : ∀ j : κ, v ≤ mass (cut x j) := fun j =>
      hm.2 ⟨cut x j,mem_iff.mp hx j,rfl⟩
    rw [mass_direct]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

theorem kills_direct {w : κ × ι → ℤ} :
    Kills w (direct A) ↔ ∀ j, Kills (cut w j) (A j) := by
  classical
  constructor
  · intro h j x hx
    let y : κ × ι → ℚ := fun ki => if ki.1 = j then x ki.2 else 0
    have hy : y ∈ direct A := by
      intro k
      by_cases he : k = j
      · subst k
        simpa [y] using hx
      · simp only [y, ite_eq_right he]
        exact (A k).zero_mem
    have hh := h y hy
    rw [pair,Fintype.sum_prod_type] at hh
    simp only [y, mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq'] at hh
    simpa [pair,cut] using hh
  · intro h x hx
    rw [pair, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero (fun j _ => h j _ (mem_iff.mp hx j))

/-- A direct-sum test space detects a target exactly when some block does. -/
theorem near_direct (hB : 0 ≤ B) :
    Near B (direct A) M ↔ ∀ j, Near B (A j) (cut M j) := by
  classical
  constructor
  · intro h j l hl ha
    let w : κ × ι → ℤ := fun ki => if ki.1 = j then l ki.2 else 0
    have hw : Height B w := by
      rintro ⟨k,i⟩
      by_cases he : k = j
      · simpa [w,he] using hl i
      · simpa [w,he] using hB
    have hwA : Kills w (direct A) := by
      apply kills_direct.mpr
      intro k x hx
      by_cases he : k = j
      · subst k
        simpa [pair,cut,w] using ha _ hx
      · simp [pair,cut,w,he]
    have hh := h w hw hwA
    rw [pairZ,Fintype.sum_prod_type] at hh
    simp only [w, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq'] at hh
    simpa [pairZ,cut] using hh
  · intro h w hw ha
    rw [pairZ,Fintype.sum_prod_type]
    exact Finset.sum_eq_zero (fun j _ =>
      h j (cut w j) (fun i => hw (j,i)) (kills_direct.mp ha j))

theorem near_repeat [Nonempty κ] {U : Submodule ℚ (ι → ℚ)} {m : ι → ℤ}
    (hB : 0 ≤ B) :
    Near B (blocks κ U) (repeated κ m) ↔ Near B U m := by
  simpa [blocks] using
    (near_direct (A := fun _ : κ => U) (M := repeated κ m) hB)

/-- The same tuple of finite-place bounds works for every component of a
feasible global certificate. -/
theorem product_decompose {v : ℚ} (hv : v ∈ Products B S (direct A) M) :
    ∃ b : κ → ℚ, (∀ j, b j ∈ Products B S (A j) (cut M j)) ∧ v = ∑ j, b j := by
  obtain ⟨x,t,hx,ht,rfl⟩ := hv
  refine ⟨fun j => B * mass (cut x j) * ∏ p ∈ S, t p,
    fun j => ⟨cut x j,t,mem_iff.mp hx j,bound_cut ht j,rfl⟩,?_⟩
  rw [mass_direct, Finset.mul_sum, Finset.sum_mul]

theorem product_lower {v : ℚ} {m : κ → ℚ}
    (hm : ∀ j, ∀ u ∈ Products B S (A j) (cut M j), m j ≤ u)
    (hv : v ∈ Products B S (direct A) M) : ∑ j, m j ≤ v := by
  obtain ⟨b,hb,rfl⟩ := product_decompose hv
  exact Finset.sum_le_sum fun j _ => hm j _ (hb j)

/-- Replicating both the affordable subspace and target scales a genuine
minimum by the number of copies, with no growth at the finite places. -/
theorem min_repeat {U : Submodule ℚ (ι → ℚ)} {m : ι → ℤ} {v : ℚ}
    (hm : IsLeast (Products B S U m) v) :
    IsLeast (Products B S (blocks κ U) (repeated κ m)) ((Fintype.card κ : ℚ) * v) := by
  constructor
  · obtain ⟨x,t,hx,ht,he⟩ := hm.1
    refine ⟨repeated κ x,t,mem_iff.mpr (fun _ => hx),bound_repeat ht,?_⟩
    rw [mass_direct,he]
    simp only [cut_repeated, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · intro u hu
    have h := product_lower (A := fun _ : κ => U) (M := repeated κ m)
      (m := fun _ => v) (fun _ _ hx => hm.2 hx) hu
    simpa using h

/-- Fixed target of the six-dimensional gap, uniform in the finite place set. -/
def gapTarget : Fin 6 → ℤ := ![0,0,1,0,0,0]

open IterationLimit in
theorem gap_target {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    liftZ gapTarget ∉ IterationLimit.A ∧ Near 7 IterationLimit.A gapTarget ∧
    IsLeast (Products 7 P IterationLimit.A gapTarget) (21/20) := by
  let r : Fin 6 → ℚ := ![1/10,-1/20,0,0,0,0]
  have hout : liftZ gapTarget ∉ IterationLimit.A := by
    norm_num [IterationLimit.mem_iff, pair_lift, pairZ, gapTarget, rowX, rowY, Fin.sum_univ_succ]
  have hs : Shifts IterationLimit.A gapTarget r 1 gapTarget := by
    refine ⟨by decide,?_,by simp⟩
    rw [IterationLimit.mem_iff, pair_sub, pair_sub, pair_lift, pair_lift]
    norm_num [pairZ, pair, gapTarget, r, rowX, rowY, Fin.sum_univ_succ]
  have hratio : 7 * mass r / ((1 : ℤ) : ℚ) = 21 / 20 := by
    norm_num [mass, r, Fin.sum_univ_succ]
  refine ⟨hout,near_seven gapTarget,?_,fun v hv => product_gap hp hout hv⟩
  rw [← hratio]
  exact product_of_shift 7 hp hs (by simp)

/-- In dimension 6k, every prime set yields exactly 21k/20 for the same
repeated target. The target remains outside the span and is recovered. -/
theorem repeated_gap (k : ℕ) (hk : 0 < k) (hS : ∀ p ∈ S, Nat.Prime p) :
    liftZ (repeated (Fin k) gapTarget) ∉ blocks (Fin k) IterationLimit.A ∧
    Near 7 (blocks (Fin k) IterationLimit.A) (repeated (Fin k) gapTarget) ∧
    IsLeast (Products 7 S (blocks (Fin k) IterationLimit.A) (repeated (Fin k) gapTarget))
      (21 * (k : ℚ) / 20) := by
  let j : Fin k := ⟨0,hk⟩
  let : Nonempty (Fin k) := ⟨j⟩
  obtain ⟨hout,hnear,hmin⟩ := gap_target hS
  refine ⟨fun h => hout (mem_iff.mp h j), (near_repeat (by norm_num)).mpr hnear, ?_⟩
  have he : 21 * (k : ℚ) / 20 = (Fintype.card (Fin k) : ℚ) * (21/20) := by
    rw [Fintype.card_fin]
    ring
  rw [he]
  exact min_repeat hmin

/-- No uniform finite threshold for the product can capture all recovered
targets. The number of copies can be chosen before the set of primes. -/
theorem unbounded (T : ℚ) :
    ∃ k : ℕ, 0 < k ∧
      Near 7 (blocks (Fin k) IterationLimit.A) (repeated (Fin k) gapTarget) ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        (Products 7 S (blocks (Fin k) IterationLimit.A) (repeated (Fin k) gapTarget)).Nonempty ∧
        ∀ v ∈ Products 7 S (blocks (Fin k) IterationLimit.A) (repeated (Fin k) gapTarget), T < v := by
  obtain ⟨n,hn⟩ := exists_nat_gt T
  have hkn : 0 < n + 1 := Nat.succ_pos n
  refine ⟨n+1,hkn,(repeated_gap (S := ∅) _ hkn (by simp)).2.1,fun S hS => ?_⟩
  have h := (repeated_gap _ hkn hS).2.2
  refine ⟨⟨_,h.1⟩,fun v hv => lt_of_lt_of_le ?_ (h.2 hv)⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℚ) n]

end Nightfall.GLN.Price.Blocks
end

/-! ## FixedGap -/
/-! Exact product for every integral target of the fixed six-coordinate example. -/
namespace Nightfall.GLN.Price.IterationLimit

def ordinaryCost (x y : ℤ) : ℚ :=
  (|2 * (x : ℚ) + y| + |-(x : ℚ) + 2 * y|) / 20

noncomputable def finiteCost (x y : ℤ) (p : ℕ) : ℚ :=
  max (padicNorm p (x : ℚ)) (padicNorm p (y : ℚ))

/-- The two row values completely determine the minimum. A single integral
representative attains all the finite-place optima simultaneously. -/
theorem all_targets {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {B : ℚ} (hB : 0 ≤ B) (m : Fin 6 → ℤ) :
    IsLeast (Products B S A m)
      (B * ordinaryCost (pairZ rowX m) (pairZ rowY m) *
        ∏ p ∈ S, finiteCost (pairZ rowX m) (pairZ rowY m) p) := by
  let x := pairZ rowX m
  let y := pairZ rowY m
  let r : Fin 6 → ℚ := ![(2 * (x : ℚ) + y) / 20, (-(x : ℚ) + 2 * y) / 20, 0, 0, 0, 0]
  let u : Fin 6 → ℚ := ![0, 0, (x : ℚ), (y : ℚ), 0, 0]
  have hr : liftZ m - r ∈ A := by
    rw [mem_iff, pair_sub, pair_sub, pair_lift, pair_lift]
    change (x : ℚ) - pair rowX r = 0 ∧ (y : ℚ) - pair rowY r = 0
    norm_num [pair, rowX, rowY, r, Fin.sum_univ_succ]
    constructor <;> ring
  have hu : liftZ m - u ∈ A := by
    rw [mem_iff, pair_sub, pair_sub, pair_lift, pair_lift]
    change (x : ℚ) - pair rowX u = 0 ∧ (y : ℚ) - pair rowY u = 0
    norm_num [pair, rowX, rowY, u, Fin.sum_univ_succ]
  have em : mass r = ordinaryCost x y := by
    norm_num [mass, r, ordinaryCost, Fin.sum_univ_succ, abs_div]
    ring
  have fnn (p : ℕ) : 0 ≤ finiteCost x y p :=
    le_max_of_le_left (padicNorm.nonneg _)
  constructor
  · refine ⟨r,finiteCost x y,hr,?_,by rw [em]⟩
    intro p _
    refine ⟨fnn p,u,hu,fun i => ?_⟩
    have hz : padicNorm p 0 ≤ finiteCost x y p := by
      rw [padicNorm.zero]; exact fnn p
    fin_cases i <;> first | exact hz | exact le_max_left _ _ | exact le_max_right _ _
  · rintro _ ⟨q,t,hq,ht,rfl⟩
    have hx : Kills rowX A := fun a ha => ((mem_iff a).mp ha).1
    have hy : Kills rowY A := fun a ha => ((mem_iff a).mp ha).2
    have hm : ordinaryCost x y ≤ mass q := by
      have h := transformed_bound q
      rw [preserve hx hq, preserve hy hq] at h
      unfold ordinaryCost
      change (|2 * (pairZ rowX m : ℚ) + pairZ rowY m| +
        |-(pairZ rowX m : ℚ) + 2 * pairZ rowY m|) / 20 ≤ mass q
      linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left hm hB)
      (Finset.prod_le_prod₀ (fun p _ => fnn p) ?_)
      (Finset.prod_nonneg fun p _ => fnn p) (mul_nonneg hB (mass_nonneg q))
    intro p hp
    obtain ⟨hb,a,ha,ht'⟩ := ht p hp
    exact max_le (finite_place_lower (hS p hp) hx ha hb ht')
      (finite_place_lower (hS p hp) hy ha hb ht')

/-- The exact recovery transition also holds at fractional heights. -/
theorem recovery_classification (B : ℚ) (m : Fin 6 → ℤ) :
    Near B A m ↔ B < 8 ∨ liftZ m ∈ A := by
  constructor
  · intro h
    by_cases hlt : B < 8
    · exact Or.inl hlt
    exact Or.inr ((near_eight_iff m).mp (fun w hw =>
      h w (fun i => (hw i).trans (le_of_not_gt hlt))))
  · rintro (hlt | hm) w hw ha
    · apply near_seven m w _ ha
      intro i
      have hh : |w i| < 8 := by exact_mod_cast (hw i).trans_lt hlt
      have h7 : |w i| ≤ 7 := by omega
      exact_mod_cast h7
    · have h := ha _ hm
      rw [pair_lift] at h
      exact_mod_cast h

def M (n : ℕ) : Fin 6 → ℤ := ![0,0,1,(n : ℤ),0,0]

theorem first_value (n : ℕ) : pairZ rowX (M n) = 1 := by
  norm_num [M, pairZ, rowX, Fin.sum_univ_succ]

theorem second_value (n : ℕ) : pairZ rowY (M n) = n := by
  norm_num [M, pairZ, rowY, Fin.sum_univ_succ]

theorem family_primitive (n : ℕ) : Primitive (M n) := by
  refine ⟨rowX,?_⟩
  norm_num [M, pairZ, rowX, Fin.sum_univ_succ]

theorem family_near_iff (B : ℚ) (n : ℕ) :
    Near B A (M n) ↔ B < 8 := by
  rw [recovery_classification, mem_iff, pair_lift, first_value]
  simp

theorem fixed_min {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {B : ℚ} (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (Products B S A (M n)) (B * (3 * (n : ℚ) + 1) / 20) := by
  have hc : ∏ p ∈ S, finiteCost 1 n p = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    let : Fact p.Prime := ⟨hS p hp⟩
    rw [finiteCost, Int.cast_one, padicNorm.one, max_eq_left (padicNorm.of_int _)]
  have h := all_targets hS hB (M n)
  rw [first_value, second_value, hc, mul_one] at h
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have he : B * ordinaryCost 1 n = B * (3 * (n : ℚ) + 1) / 20 := by
    rw [ordinaryCost, Int.cast_one, Int.cast_natCast,
      abs_of_nonneg (by linarith : (0:ℚ) ≤ 2 * 1 + n),
      abs_of_nonneg (by linarith : (0:ℚ) ≤ -1 + 2 * n)]
    ring
  rwa [he] at h

/-- The same primitive target defeats every finite set of primes, even when
the set is chosen after the target and the desired gap are known. -/
theorem fixed_unbounded (T : ℚ) :
    ∃ n : ℕ, 1 ≤ n ∧ Primitive (M n) ∧ Near 7 A (M n) ∧
      T < 7 * (3 * (n : ℚ) + 1) / 20 ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        IsLeast (Products 7 S A (M n)) (7 * (3 * (n : ℚ) + 1) / 20) := by
  obtain ⟨k,hk⟩ := exists_nat_gt T
  refine ⟨k+1, by omega, family_primitive _, near_seven _, ?_,
          fun S hS => fixed_min hS (by norm_num) (by omega)⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℚ) k]

/-- Every prime sees exactly the p-adic norm of the gcd of the two row values. -/
theorem finiteCost_gcd (x y : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    finiteCost x y p = padicNorm p (Int.gcd x y : ℚ) := by
  let : Fact p.Prime := ⟨hp⟩
  have dv (a b : ℤ) (h : a ∣ b) : padicNorm p (b : ℚ) ≤ padicNorm p (a : ℚ) := by
    obtain ⟨z,rfl⟩ := h
    rw [Int.cast_mul, padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
  rw [finiteCost, ← Int.cast_natCast]
  refine le_antisymm (max_le (dv _ _ (Int.gcd_dvd_left x y))
    (dv _ _ (Int.gcd_dvd_right x y))) ?_
  rw [Int.gcd_eq_gcd_ab, Int.cast_add]
  exact padicNorm.nonarchimedean.trans (max_le_max (dv _ _ (dvd_mul_right x _))
    (dv _ _ (dvd_mul_right y _)))

theorem all_targets_gcd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {B : ℚ} (hB : 0 ≤ B) (m : Fin 6 → ℤ) :
    IsLeast (Products B S A m)
      (B * ordinaryCost (pairZ rowX m) (pairZ rowY m) *
        ∏ p ∈ S, padicNorm p (Int.gcd (pairZ rowX m) (pairZ rowY m) : ℚ)) := by
  have h := all_targets hS hB m
  have he : (∏ p ∈ S, finiteCost (pairZ rowX m) (pairZ rowY m) p) =
      ∏ p ∈ S, padicNorm p (Int.gcd (pairZ rowX m) (pairZ rowY m) : ℚ) :=
    Finset.prod_congr rfl fun p hp => finiteCost_gcd _ _ (hS p hp)
  rwa [he] at h

end Nightfall.GLN.Price.IterationLimit

/-! ## TwoRounds -/
/-! An explicit two-round proof for the six-coordinate obstruction. -/
namespace Nightfall.GLN.Price.Cuts

open Nightfall.GLN.Price.IterationLimit

/-- The zero-price equations are all integral vectors in the affordable rational span.
The only other premises are the signed coordinate bounds. -/
def sixBase : Rules (Fin 6) := fun f b =>
  (b = 0 ∧ liftZ f ∈ A) ∨ (b = 7 ∧ ∃ i, f = unitV i ∨ f = -unitV i)

namespace TwoRounds

def x : Fin 6 → ℤ := unitV 2
def y : Fin 6 → ℤ := unitV 3
def U : Fin 6 → ℤ := (2 : ℤ) • x + y
def V : Fin 6 → ℤ := -x + (2 : ℤ) • y

private theorem congruence {f g : Fin 6 → ℤ} {b : ℤ} (hf : Der sixBase f b)
    (he : liftZ (g - f) ∈ A) : Der sixBase g b := by
  have h : Der sixBase (g - f) 0 := .hyp (.inl ⟨rfl,he⟩)
  simpa only [sub_add_cancel, zero_add] using h.add hf

/-- Dividing both signed bounds by four retains a nonzero integer bound. -/
theorem first_round : Der sixBase U 1 ∧ Der sixBase (-U) 1 ∧
    Der sixBase V 1 ∧ Der sixBase (-V) 1 := by
  have plus (i : Fin 6) : Der sixBase (unitV i) 7 := .hyp (.inr ⟨rfl,i,Or.inl rfl⟩)
  have minus (i : Fin 6) : Der sixBase (-unitV i) 7 := .hyp (.inr ⟨rfl,i,Or.inr rfl⟩)
  refine ⟨.cut (b := 7) 4 (by decide) (congruence (plus 0) ?_) (by decide),
    .cut (b := 7) 4 (by decide) (congruence (minus 0) ?_) (by decide),
    .cut (b := 7) 4 (by decide) (congruence (plus 1) ?_) (by decide),
    .cut (b := 7) 4 (by decide) (congruence (minus 1) ?_) (by decide)⟩ <;>
    simp only [mem_iff, pair_lift, sub_eq_add_neg, U, V, x, y, dot_add, dot_neg, dot_scale, dot_unit] <;>
    norm_num [rowX, rowY]

/-- Exact identities 5x = 2U − V and 5y = U + 2V close the second round. -/
theorem second_round : Der sixBase x 0 ∧ Der sixBase (-x) 0 ∧
    Der sixBase y 0 ∧ Der sixBase (-y) 0 := by
  obtain ⟨hu,hu',hv,hv'⟩ := first_round
  have hx : (5 : ℤ) • x = (2 : ℤ) • U + -V := by
    funext i; simp [U,V]; ring
  have hx' : (5 : ℤ) • (-x) = (2 : ℤ) • (-U) + V := by
    funext i; simp [U,V]; ring
  have hy : (5 : ℤ) • y = U + (2 : ℤ) • V := by
    funext i; simp [U,V]; ring
  have hy' : (5 : ℤ) • (-y) = -U + (2 : ℤ) • (-V) := by
    funext i; simp [U,V]; ring
  refine ⟨.cut (b := 3) 5 (by decide) ?_ (by decide),
    .cut (b := 3) 5 (by decide) ?_ (by decide),
    .cut (b := 3) 5 (by decide) ?_ (by decide),
    .cut (b := 3) 5 (by decide) ?_ (by decide)⟩
  · rw [hx]
    exact (hu.scale 2 (by decide)).add hv'
  · rw [hx']
    exact (hu'.scale 2 (by decide)).add hv
  · rw [hy]
    exact hu.add (hv.scale 2 (by decide))
  · rw [hy']
    exact hu'.add (hv'.scale 2 (by decide))

private theorem signed_scale {f : Fin 6 → ℤ} (hf : Der sixBase f 0)
    (hn : Der sixBase (-f) 0) (a : ℤ) : Der sixBase (a • f) 0 := by
  rcases le_total 0 a with h | h
  · simpa only [mul_zero] using hf.scale a h
  · simpa only [mul_zero, neg_smul, smul_neg, neg_neg] using hn.scale (-a) (neg_nonneg.mpr h)

/-- The same four rounded bounds certify every target using only equations
and linear combinations after the two rounds of cuts. -/
theorem derive_all (f : Fin 6 → ℤ) : Der sixBase f 0 := by
  obtain ⟨hx,hx',hy,hy'⟩ := second_round
  have hu := signed_scale hx hx' (pairZ rowX f)
  have hv := signed_scale hy hy' (pairZ rowY f)
  apply congruence (hu.add hv)
  simp only [mem_iff, pair_lift, sub_eq_add_neg, x, y, dot_add, dot_neg, dot_scale, dot_unit]
  simp [rowX, rowY]

theorem derive_both (f : Fin 6 → ℤ) : Der sixBase f 0 ∧ Der sixBase (-f) 0 :=
  ⟨derive_all f, derive_all (-f)⟩

end TwoRounds
end Nightfall.GLN.Price.Cuts

/-! ## RankLower -/
/-! Exact cut depth for the six-coordinate family. -/
namespace Nightfall.GLN.Price.Cuts

/-- The same rules as Der, with an upper bound on the number of nested cuts.
Independent cuts may occur at the same depth. All linear operations are free. -/
inductive DerAt {ι : Type} (S : Rules ι) : ℕ → (ι → ℤ) → ℤ → Prop
  | hyp {n f b} : S f b → DerAt S n f b
  | zero {n} : DerAt S n 0 0
  | add {n f g b c} : DerAt S n f b → DerAt S n g c → DerAt S n (f + g) (b + c)
  | scale {n f b} (d : ℤ) : 0 ≤ d → DerAt S n f b → DerAt S n (d • f) (d * b)
  | weak {n f b c} : DerAt S n f b → b ≤ c → DerAt S n f c
  | cut {n f b c} (d : ℤ) : 0 < d → DerAt S n (d • f) b → b < d * (c + 1) →
      DerAt S (n + 1) f c

theorem DerAt.forget {ι : Type} {S : Rules ι} {n : ℕ} {f : ι → ℤ} {b : ℤ}
    (h : DerAt S n f b) : Der S f b := by
  induction h with
  | hyp h => exact .hyp h
  | zero => exact .zero
  | add _ _ h k => exact .add h k
  | scale d hd _ h => exact .scale d hd h
  | weak _ le h => exact .weak h le
  | cut d hd _ le h => exact .cut d hd h le

namespace Rank
open Nightfall.GLN.Price.IterationLimit
open Nightfall.GLN.Price.Cuts.TwoRounds

/-- Twenty times the support function of the four rational test points
obtained by giving either sign to each of the two transformed coordinates. -/
def gauge (f : Fin 6 → ℤ) : ℤ :=
  7 * (|2 * pairZ rowX f + pairZ rowY f| + |-pairZ rowX f + 2 * pairZ rowY f|)

theorem gauge_zero_of_mem {f : Fin 6 → ℤ} (h : liftZ f ∈ A) : gauge f = 0 := by
  rw [mem_iff, pair_lift, pair_lift] at h
  have hx : pairZ rowX f = 0 := by exact_mod_cast h.1
  have hy : pairZ rowY f = 0 := by exact_mod_cast h.2
  simp [gauge,hx,hy]

theorem gauge_gap {f : Fin 6 → ℤ} (h : liftZ f ∉ A) : 21 ≤ gauge f := by
  have hn : ¬ (pairZ rowX f = 0 ∧ pairZ rowY f = 0) := by
    rintro ⟨hx,hy⟩
    exact h (by simp [mem_iff,hx,hy])
  have h₁ := abs_le.mp (le_refl |2 * pairZ rowX f + pairZ rowY f|)
  have h₂ := abs_le.mp (le_refl |-pairZ rowX f + 2 * pairZ rowY f|)
  unfold gauge
  omega

theorem gauge_base {f : Fin 6 → ℤ} {b : ℤ} (h : sixBase f b) : gauge f ≤ 20 * b := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,i,rfl | rfl⟩
  · rw [gauge_zero_of_mem h]; decide
  · fin_cases i <;> norm_num [gauge,rowX,rowY]
  · fin_cases i <;> norm_num [gauge,rowX,rowY]

theorem gauge_add (f g : Fin 6 → ℤ) : gauge (f+g) ≤ gauge f + gauge g := by
  have h₁ := abs_add_le (2 * pairZ rowX f + pairZ rowY f) (2 * pairZ rowX g + pairZ rowY g)
  have h₂ := abs_add_le (-pairZ rowX f + 2 * pairZ rowY f) (-pairZ rowX g + 2 * pairZ rowY g)
  simp only [gauge,dot_add]
  rw [show 2 * (pairZ rowX f + pairZ rowX g) + (pairZ rowY f + pairZ rowY g) =
       (2 * pairZ rowX f + pairZ rowY f) + (2 * pairZ rowX g + pairZ rowY g) by ring,
      show -(pairZ rowX f + pairZ rowX g) + 2 * (pairZ rowY f + pairZ rowY g) =
       (-pairZ rowX f + 2 * pairZ rowY f) + (-pairZ rowX g + 2 * pairZ rowY g) by ring]
  omega

theorem gauge_scale (f : Fin 6 → ℤ) {d : ℤ} (hd : 0 ≤ d) :
    gauge (d • f) = d * gauge f := by
  simp only [gauge,dot_scale]
  rw [show 2 * (d * pairZ rowX f) + d * pairZ rowY f =
        d * (2 * pairZ rowX f + pairZ rowY f) by ring,
      show -(d * pairZ rowX f) + 2 * (d * pairZ rowY f) =
        d * (-pairZ rowX f + 2 * pairZ rowY f) by ring,
      abs_mul, abs_mul, abs_of_nonneg hd]
  ring

/-- At depth zero every inequality is valid on the original points. At
depth one every inequality remains valid on the points scaled by one half. -/
theorem one_round_bound {n : ℕ} {f : Fin 6 → ℤ} {b : ℤ}
    (h : DerAt sixBase n f b) (hn : n ≤ 1) :
    gauge f ≤ (20 * ((n : ℤ) + 1)) * b := by
  induction h with
  | @hyp n f b h =>
    have hl := gauge_base h
    have hg : 0 ≤ gauge f := by unfold gauge; positivity
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> norm_num <;> omega
  | zero => simp [gauge]
  | add _ _ ih ik =>
    rw [mul_add]
    exact (gauge_add _ _).trans (add_le_add (ih hn) (ik hn))
  | scale d hd _ ih =>
    rw [gauge_scale _ hd, mul_left_comm _ d]
    exact mul_le_mul_of_nonneg_left (ih hn) hd
  | weak _ hle ih =>
    exact (ih hn).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  | @cut n f b c d hd _ hc ih =>
    have hn0 : n = 0 := by omega
    subst n
    have hb := ih (by decide)
    rw [gauge_scale _ hd.le] at hb
    norm_num at hb ⊢
    have hl : gauge f < 20 * (c+1) := by
      apply (mul_lt_mul_iff_right₀ hd).mp
      rw [mul_left_comm d]
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left hc (by decide))
    by_cases hm : liftZ f ∈ A
    · rw [gauge_zero_of_mem hm] at hl ⊢
      omega
    · have := gauge_gap hm
      omega

theorem one_round_iff {n : ℕ} (hn : n ≤ 1) (f : Fin 6 → ℤ) :
    DerAt sixBase n f 0 ↔ liftZ f ∈ A := by
  refine ⟨?_, fun h => .hyp (.inl ⟨rfl,h⟩)⟩
  intro h
  have hb := one_round_bound h hn
  rw [mul_zero] at hb
  by_contra hm
  have := gauge_gap hm
  omega

private theorem congruenceAt {n : ℕ} {f g : Fin 6 → ℤ} {b : ℤ} (hf : DerAt sixBase n f b)
    (he : liftZ (g - f) ∈ A) : DerAt sixBase n g b := by
  have h : DerAt sixBase n (g - f) 0 := .hyp (.inl ⟨rfl,he⟩)
  simpa only [sub_add_cancel, zero_add] using h.add hf

/-- Dividing both signed bounds by four retains a nonzero integer bound. -/
theorem first_round_at : DerAt sixBase 1 U 1 ∧ DerAt sixBase 1 (-U) 1 ∧
    DerAt sixBase 1 V 1 ∧ DerAt sixBase 1 (-V) 1 := by
  have plus (i : Fin 6) : DerAt sixBase 0 (unitV i) 7 := .hyp (.inr ⟨rfl,i,Or.inl rfl⟩)
  have minus (i : Fin 6) : DerAt sixBase 0 (-unitV i) 7 := .hyp (.inr ⟨rfl,i,Or.inr rfl⟩)
  refine ⟨.cut (b := 7) 4 (by decide) (congruenceAt (plus 0) ?_) (by decide),
    .cut (b := 7) 4 (by decide) (congruenceAt (minus 0) ?_) (by decide),
    .cut (b := 7) 4 (by decide) (congruenceAt (plus 1) ?_) (by decide),
    .cut (b := 7) 4 (by decide) (congruenceAt (minus 1) ?_) (by decide)⟩ <;>
    simp only [mem_iff, pair_lift, sub_eq_add_neg, U, V, x, y, dot_add, dot_neg, dot_scale, dot_unit] <;>
    norm_num [rowX, rowY]

/-- Exact identities 5x = 2U − V and 5y = U + 2V close the second round. -/
theorem second_round_at : DerAt sixBase 2 x 0 ∧ DerAt sixBase 2 (-x) 0 ∧
    DerAt sixBase 2 y 0 ∧ DerAt sixBase 2 (-y) 0 := by
  obtain ⟨hu,hu',hv,hv'⟩ := first_round_at
  have hx : (5 : ℤ) • x = (2 : ℤ) • U + -V := by
    funext i; simp [U,V]; ring
  have hx' : (5 : ℤ) • (-x) = (2 : ℤ) • (-U) + V := by
    funext i; simp [U,V]; ring
  have hy : (5 : ℤ) • y = U + (2 : ℤ) • V := by
    funext i; simp [U,V]; ring
  have hy' : (5 : ℤ) • (-y) = -U + (2 : ℤ) • (-V) := by
    funext i; simp [U,V]; ring
  refine ⟨.cut (b := 3) 5 (by decide) ?_ (by decide),
    .cut (b := 3) 5 (by decide) ?_ (by decide),
    .cut (b := 3) 5 (by decide) ?_ (by decide),
    .cut (b := 3) 5 (by decide) ?_ (by decide)⟩
  · rw [hx]
    exact (hu.scale 2 (by decide)).add hv'
  · rw [hx']
    exact (hu'.scale 2 (by decide)).add hv
  · rw [hy]
    exact hu.add (hv.scale 2 (by decide))
  · rw [hy']
    exact hu'.add (hv'.scale 2 (by decide))

private theorem signed_scaleAt {f : Fin 6 → ℤ} (hf : DerAt sixBase 2 f 0)
    (hn : DerAt sixBase 2 (-f) 0) (a : ℤ) : DerAt sixBase 2 (a • f) 0 := by
  rcases le_total 0 a with h | h
  · simpa only [mul_zero] using hf.scale a h
  · simpa only [mul_zero, neg_smul, smul_neg, neg_neg] using hn.scale (-a) (neg_nonneg.mpr h)

/-- The same four rounded bounds certify every target using only equations
and linear combinations after the two rounds of cuts. -/
theorem at_two (f : Fin 6 → ℤ) : DerAt sixBase 2 f 0 := by
  obtain ⟨hx,hx',hy,hy'⟩ := second_round_at
  have hu := signed_scaleAt hx hx' (pairZ rowX f)
  have hv := signed_scaleAt hy hy' (pairZ rowY f)
  apply congruenceAt (hu.add hv)
  simp only [mem_iff, pair_lift, sub_eq_add_neg, x, y, dot_add, dot_neg, dot_scale, dot_unit]
  simp [rowX, rowY]

/-- Exactly two rounds are required for every target outside the original span. -/
theorem rank_two {f : Fin 6 → ℤ} (hout : liftZ f ∉ A) :
    IsLeast {n : ℕ | DerAt sixBase n f 0} 2 := by
  refine ⟨at_two f, ?_⟩
  intro n h
  by_contra hn
  exact hout ((one_round_iff (n := n) (by omega) f).mp h)

/-- Simultaneous proof of both signs has the same minimum depth. -/
theorem rank_two_both {f : Fin 6 → ℤ} (hout : liftZ f ∉ A) :
    IsLeast {n : ℕ | DerAt sixBase n f 0 ∧ DerAt sixBase n (-f) 0} 2 :=
  ⟨⟨at_two f,at_two (-f)⟩,fun _ h => (rank_two hout).2 h.1⟩

end Rank
end Nightfall.GLN.Price.Cuts

/-! ## RankBridge -/
/-! Depth preservation with only the four original offers and the coordinate box. -/
namespace Nightfall.GLN.Price.Cuts

theorem DerAt.substitute {ι : Type} {S T : Rules ι} {n : ℕ} {f : ι → ℤ} {b : ℤ}
    (h : DerAt S n f b) (hT : ∀ m g c, S g c → DerAt T m g c) : DerAt T n f b := by
  induction h with
  | hyp h => exact hT _ _ _ h
  | zero => exact .zero
  | add _ _ h k => exact .add h k
  | scale d hd _ h => exact .scale d hd h
  | weak _ le h => exact .weak h le
  | cut d hd _ le h => exact .cut d hd h le

namespace Rank

open Nightfall.GLN.Price.IterationLimit

def offers : Fin 4 → Fin 6 → ℤ := ![f₁,f₂,f₃,f₄]

def price : Fin 4 → ℚ := fun _ => 0

def fourBase : Rules (Fin 6) := premises 7 offers price 0

theorem offer_in_A (k : Fin 4) : liftZ (offers k) ∈ A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := witnesses_mem
  fin_cases k <;> first | exact h₁ | exact h₂ | exact h₃ | exact h₄

theorem four_pool : Pool offers price 0 = A := by
  refine le_antisymm ?_ ?_
  · rw [Pool, Submodule.span_le]
    rintro _ ⟨k,_,rfl⟩
    exact offer_in_A k
  · rw [witnesses_span,Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact offer_mem offers (k := 0) le_rfl
    · exact offer_mem offers (k := 1) le_rfl
    · exact offer_mem offers (k := 2) le_rfl
    · exact offer_mem offers (k := 3) le_rfl

/-- Every integral vector in the span is an integer combination of the
four offers. This eliminates the extra equations without any cut. -/
theorem integral_expansion {f : Fin 6 → ℤ} (h : liftZ f ∈ A) :
    f = f 0 • f₁ + f 1 • f₂ + (f 4 + 2*f 0 - f 1) • f₃ +
      (f 5 + f 0 + 2*f 1) • f₄ := by
  rw [mem_iff, pair_lift, pair_lift] at h
  have hx : pairZ rowX f = 0 := by exact_mod_cast h.1
  have hy : pairZ rowY f = 0 := by exact_mod_cast h.2
  norm_num [pairZ,rowX,rowY,Fin.sum_univ_succ] at hx hy
  funext i
  fin_cases i <;> norm_num [f₁,f₂,f₃,f₄] <;> omega

private theorem scale_offer (n : ℕ) (k : Fin 4) (a : ℤ) :
    DerAt fourBase n (a • offers k) 0 := by
  have hp : DerAt fourBase n (offers k) 0 := .hyp (.inr ⟨rfl,k,le_rfl,.inl rfl⟩)
  have hn : DerAt fourBase n (-offers k) 0 := .hyp (.inr ⟨rfl,k,le_rfl,.inr rfl⟩)
  rcases le_total 0 a with h | h
  · simpa only [mul_zero] using hp.scale a h
  · simpa only [mul_zero, neg_smul, smul_neg, neg_neg] using hn.scale (-a) (neg_nonneg.mpr h)

theorem four_iff {n : ℕ} {f : Fin 6 → ℤ} {b : ℤ} :
    DerAt fourBase n f b ↔ DerAt sixBase n f b := by
  constructor
  · intro h
    apply h.substitute
    rintro m g c (hc | ⟨rfl,k,_,rfl | rfl⟩)
    · exact .hyp (.inr hc)
    · exact .hyp (.inl ⟨rfl,offer_in_A k⟩)
    · have he : liftZ (-offers k) = -liftZ (offers k) := by funext i; simp [liftZ]
      exact .hyp (.inl ⟨rfl,he.symm ▸ A.neg_mem (offer_in_A k)⟩)
  · intro h
    apply h.substitute
    rintro m g c (⟨rfl,hg⟩ | hc)
    · rw [integral_expansion hg]
      exact (((scale_offer m 0 (g 0)).add (scale_offer m 1 (g 1))).add
        (scale_offer m 2 (g 4 + 2*g 0 - g 1))).add
        (scale_offer m 3 (g 5 + g 0 + 2*g 1))
    · exact .hyp (.inl hc)

theorem four_at_two (f : Fin 6 → ℤ) : DerAt (premises 7 offers price 0) 2 f 0 :=
  four_iff.mpr (at_two f)

theorem four_at_one_iff (f : Fin 6 → ℤ) :
    DerAt (premises 7 offers price 0) 1 f 0 ↔ liftZ f ∈ A :=
  four_iff.trans (one_round_iff le_rfl f)

theorem four_rank_two {f : Fin 6 → ℤ} (hout : liftZ f ∉ A) :
    IsLeast {n : ℕ | DerAt (premises 7 offers price 0) n f 0} 2 :=
  ⟨four_at_two f,fun _ h => (rank_two hout).2 (four_iff.mp h)⟩

theorem four_rank_two_both {f : Fin 6 → ℤ} (hout : liftZ f ∉ A) :
    IsLeast {n : ℕ | DerAt (premises 7 offers price 0) n f 0 ∧
      DerAt (premises 7 offers price 0) n (-f) 0} 2 :=
  ⟨⟨four_at_two f,four_at_two (-f)⟩,fun _ h => (four_rank_two hout).2 h.1⟩

/-- Every nonzero target has minimum price zero. Below zero no offer is available,
and a single coordinate test detects the target. -/
theorem four_exact {f : Fin 6 → ℤ} (hf : f ≠ 0) :
    Exact 7 offers price f 0 := by
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  refine exact_of_lower (l := unitV i) ?_ ?_ ?_ ?_
  · simpa using (near_iff_der.mpr (four_at_two f).forget)
  · intro j
    by_cases h : i = j <;> norm_num [unitV,h]
  · simpa [pairZ,unitV] using hi
  · intro k hk
    exact False.elim ((lt_irrefl (0 : ℚ)) hk)

/-- The obstruction and the exact two-round derivation refer to the same
finite offer pool at its true minimum price. -/
theorem four_separation {f : Fin 6 → ℤ} (hout : liftZ f ∉ A) :
    Exact 7 offers price f 0 ∧
    IsLeast {n : ℕ | DerAt (premises 7 offers price 0) n f 0} 2 ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∀ v ∈ Products 7 S (Pool offers price 0) f, 21/20 ≤ v := by
  have hf : f ≠ 0 := by
    intro h
    exact hout (by simp [mem_iff,h,pairZ])
  refine ⟨four_exact hf,four_rank_two hout,?_⟩
  rw [four_pool]
  exact fun _ hS _ hv => product_gap hS hout hv

end Rank
end Nightfall.GLN.Price.Cuts
