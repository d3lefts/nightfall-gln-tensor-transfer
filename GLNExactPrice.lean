module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Exact prices and local residuals

NIGHTFALL Research · 30 December 2026 · v2.0
Lean 4.36.0 with Mathlib. All claims below are finite. -/

/-! ## GLNInterface -/

/-! Three verbatim definitions from NIGHTFALL Challenge.lean, commit
5839f0d7f04ab29d34d022d5eac861ea94f7e597. No challenge proof is imported. -/
noncomputable section
namespace Nightfall.GLN

def BddMatrix {α β : Type*} (B : ℝ) (T : Matrix α β ℤ) : Prop :=
  ∀ i j, |(T i j : ℝ)| ≤ B

def matrixPair {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j

def NearMatrix {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, BddMatrix H ℓ → (∀ f ∈ F, matrixPair ℓ f = 0) → matrixPair ℓ T = 0

end Nightfall.GLN
end

/-! ## PriceBase -/

/-! Rational shifts of a finite integer coefficient. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι]

def liftZ (x : ι → ℤ) : ι → ℚ := fun i => x i

def pairZ (w m : ι → ℤ) : ℤ := ∑ i, w i * m i

def pair (w : ι → ℤ) (x : ι → ℚ) : ℚ := ∑ i, (w i : ℚ) * x i

def mass (x : ι → ℚ) : ℚ := ∑ i, |x i|

def Height (B : ℚ) (w : ι → ℤ) : Prop := ∀ i, |(w i : ℚ)| ≤ B

def Kills (w : ι → ℤ) (A : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ x ∈ A, pair w x = 0

def Near (B : ℚ) (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) : Prop :=
  ∀ w, Height B w → Kills w A → pairZ w M = 0

def Plane (A : Submodule ℚ (ι → ℚ)) (w : ι → ℤ) : Prop :=
  ∀ x, x ∈ A ↔ pair w x = 0

def Primitive (w : ι → ℤ) : Prop := ∃ z, pairZ w z = 1

def Peak (w : ι → ℤ) (W : ℚ) : Prop := 0 < W ∧ Height W w ∧ ∃ j, |(w j : ℚ)| = W

def Shifts (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) (r : ι → ℚ) (g : ℤ) (z : ι → ℤ) : Prop :=
  0 < g ∧ liftZ M - r ∈ A ∧ liftZ M - (g : ℚ) • liftZ z ∈ A

@[simp] theorem pair_lift (w M : ι → ℤ) : pair w (liftZ M) = (pairZ w M : ℚ) := by
  simp [pair, liftZ, pairZ]

theorem pair_sub (w : ι → ℤ) (x y : ι → ℚ) : pair w (x - y) = pair w x - pair w y := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_smul (w : ι → ℤ) (a : ℚ) (x : ι → ℚ) : pair w (a • x) = a * pair w x := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem mass_nonneg (r : ι → ℚ) : 0 ≤ mass r :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem pair_bound {w : ι → ℤ} {B : ℚ} (hw : Height B w) (r : ι → ℚ) :
    |pair w r| ≤ B * mass r := by
  unfold pair mass
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)

end Nightfall.GLN.Price
end

/-! ## Quotient -/

/-! Two shifts, one small and one integral and divisible. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι] {B W : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {w M : ι → ℤ} {r : ι → ℚ} {g : ℤ} {z : ι → ℤ}

theorem preserve (ha : Kills w A) (hr : liftZ M - r ∈ A) : pair w r = (pairZ w M : ℚ) := by
  have h := ha _ hr
  rw [pair_sub, pair_lift] at h
  exact (sub_eq_zero.mp h).symm

theorem div_relation (hs : Shifts A M r g z) (ha : Kills w A) :
    (pairZ w M : ℚ) = (g : ℚ) * (pairZ w z : ℚ) := by
  have h := preserve ha hs.2.2
  rw [pair_smul, pair_lift] at h
  exact h.symm

theorem shift_lower (hs : Shifts A M r g z) (ha : Kills w A) (hn : pairZ w M ≠ 0) :
    (g : ℚ) ≤ |(pairZ w M : ℚ)| := by
  have he := div_relation hs ha
  have hnz : pairZ w z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, mul_zero] at he
    exact hn (by exact_mod_cast he)
  have hone : (1 : ℚ) ≤ |(pairZ w z : ℚ)| := by
    have hi : (1 : ℤ) ≤ |pairZ w z| := by
      have := abs_pos.mpr hnz
      omega
    exact_mod_cast hi
  have hg : 0 < (g : ℚ) := by exact_mod_cast hs.1
  rw [he, abs_mul, abs_of_pos hg]
  exact le_mul_of_one_le_right hg.le hone

theorem recover_of_shifts (hs : Shifts A M r g z) (h : B * mass r < g) : Near B A M := by
  intro l hl ha
  by_contra hn
  have hb := pair_bound hl r
  rw [preserve ha hs.2.1] at hb
  exact (not_lt_of_ge ((shift_lower hs ha hn).trans hb)) h

theorem plane_kills (ha : Plane A w) : Kills w A := fun x hx => (ha x).mp hx

theorem shift_ratio_lower (ha : Plane A w) (hw : Peak w W) (hn : pairZ w M ≠ 0)
    (hs : Shifts A M r g z) (hB : 0 ≤ B) :
    B / W ≤ B * mass r / (g : ℚ) := by
  have hg : 0 < (g : ℚ) := by exact_mod_cast hs.1
  have hb := pair_bound hw.2.1 r
  rw [preserve (plane_kills ha) hs.2.1] at hb
  have hle := (shift_lower hs (plane_kills ha) hn).trans hb
  rw [div_le_div_iff₀ hw.1 hg]
  exact (mul_le_mul_of_nonneg_left hle hB).trans_eq (by ring)

theorem ordinary_attain (ha : Plane A w) (hw : Peak w W) (M : ι → ℤ) :
    ∃ r, liftZ M - r ∈ A ∧ mass r = |(pairZ w M : ℚ)| / W := by
  classical
  obtain ⟨j, hj⟩ := hw.2.2
  have hj0 : (w j : ℚ) ≠ 0 := abs_pos.mp (hj.symm ▸ hw.1 : (0 : ℚ) < |(w j : ℚ)|)
  let r : ι → ℚ := fun i => if i = j then (pairZ w M : ℚ) / (w j : ℚ) else 0
  refine ⟨r, (ha _).mpr ?_, ?_⟩
  · rw [pair_sub, pair_lift, sub_eq_zero]
    simp [pair, r, mul_ite]
    field_simp
  · simp [mass, r, abs_div, hj, apply_ite abs]

theorem shift_attain (ha : Plane A w) (hw : Peak w W) (hp : Primitive w)
    (hn : pairZ w M ≠ 0) :
    ∃ r g z, Shifts A M r g z ∧ mass r = (g : ℚ) / W := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨r, hr, he⟩ := ordinary_attain ha hw M
  refine ⟨r, |pairZ w M|, (fun i => Int.sign (pairZ w M) * u i), ⟨abs_pos.mpr hn, hr, ?_⟩, ?_⟩
  · apply (ha _).mpr
    rw [pair_sub, pair_lift, pair_smul, pair_lift, sub_eq_zero]
    have hsg : pairZ w (fun i => Int.sign (pairZ w M) * u i) = Int.sign (pairZ w M) := by
      conv_rhs => rw [← mul_one (Int.sign (pairZ w M))]
      have hmul : ∀ k : ℤ, pairZ w (fun i => k * u i) = k * pairZ w u := by
        intro k
        unfold pairZ
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, hu]
    rw [hsg]
    have hsign : pairZ w M = |pairZ w M| * Int.sign (pairZ w M) := by
      rcases lt_or_gt_of_ne hn with h | h
      · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]; ring
      · rw [Int.sign_eq_one_of_pos h, abs_of_pos h, mul_one]
    exact_mod_cast hsign
  · simpa using he

theorem shift_ratio_attained (ha : Plane A w) (hw : Peak w W) (hp : Primitive w)
    (hn : pairZ w M ≠ 0) (B : ℚ) :
    ∃ r g z, Shifts A M r g z ∧ B * mass r / (g : ℚ) = B / W := by
  obtain ⟨r, g, z, hs, he⟩ := shift_attain ha hw hp hn
  have hg : 0 < (g : ℚ) := by exact_mod_cast hs.1
  refine ⟨r, g, z, hs, ?_⟩
  rw [he]
  field_simp

theorem hyperplane_iff (ha : Plane A w) (hw : Peak w W) (hp : Primitive w) :
    Near B A M ↔ pairZ w M = 0 ∨ B < W := by
  constructor
  · intro h
    by_cases hh : B < W
    · exact Or.inr hh
    · exact Or.inl (h w (fun i => (hw.2.1 i).trans (le_of_not_gt hh)) (plane_kills ha))
  · intro h
    by_cases hz : pairZ w M = 0
    · intro l _ hl
      have hx := hl (liftZ M) ((ha _).mpr (by simp [hz]))
      simpa using hx
    obtain ⟨r, g, z, hs, he⟩ := shift_attain ha hw hp hz
    have hg : 0 < (g : ℚ) := by exact_mod_cast hs.1
    apply recover_of_shifts hs
    rw [he, ← mul_div_assoc, div_lt_iff₀ hw.1, mul_comm B]
    exact mul_lt_mul_of_pos_left (h.resolve_left hz) hg

end Nightfall.GLN.Price
end

/-! ## PrimeIdentity -/

/-! The exact loss from omitting finite places, with normalized p-adic norms. -/
namespace Nightfall.GLN.Price

private theorem norm_factor {L : ℤ} (hL : L ≠ 0) {p : ℕ} (hp : Nat.Prime p) :
    padicNorm p (L : ℚ) = ((p : ℚ) ^ L.natAbs.factorization p)⁻¹ := by
  rw [padicNorm.eq_zpow_of_ne_zero (Int.cast_ne_zero.mpr hL), padicValRat.of_int,
    padicValInt, Nat.factorization_def _ hp, zpow_neg, zpow_natCast]

/-- A finite product containing all prime divisors of a nonzero integer is exact. -/
theorem int_product_eq_one {L : ℤ} {S : Finset ℕ} (hL : L ≠ 0)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : L.natAbs.primeFactors ⊆ S) :
    |(L : ℚ)| * (∏ p ∈ S, padicNorm p (L : ℚ)) = 1 := by
  have hn := Int.natAbs_ne_zero.mpr hL
  have hfac : |(L : ℚ)| = ∏ p ∈ L.natAbs.primeFactors, (p : ℚ) ^ L.natAbs.factorization p := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
    have habs : (L.natAbs : ℚ) = |(L : ℚ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simpa only [Nat.cast_prod, Nat.cast_pow, habs] using h
  have hrest : ∏ p ∈ L.natAbs.primeFactors, padicNorm p (L : ℚ) =
      ∏ p ∈ S, padicNorm p (L : ℚ) := by
    apply Finset.prod_subset hc
    intro p hps hpn
    let : Fact p.Prime := ⟨hp p hps⟩
    exact (padicNorm.int_eq_one_iff L).mpr fun hd =>
      hpn (Nat.mem_primeFactors.mpr ⟨hp p hps, Int.natCast_dvd.mp hd, hn⟩)
  rw [← hrest, Finset.prod_congr (s₂ := L.natAbs.primeFactors) rfl
    (fun p h => norm_factor hL (Nat.prime_of_mem_primeFactors h)),
    Finset.prod_inv_distrib, ← hfac]
  exact mul_inv_cancel₀ (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hL))

/-- The multiplier left by a prescribed prime set consists of exactly the omitted prime powers. -/
theorem int_product_missing {L : ℤ} {S : Finset ℕ} (hL : L ≠ 0)
    (hp : ∀ p ∈ S, Nat.Prime p) :
    |(L : ℚ)| * (∏ p ∈ S, padicNorm p (L : ℚ)) =
    ∏ p ∈ L.natAbs.primeFactors \ S, (p : ℚ) ^ L.natAbs.factorization p := by
  have hu : ∀ p ∈ S ∪ L.natAbs.primeFactors, Nat.Prime p := by
    intro p h
    exact (Finset.mem_union.mp h).elim (hp p) Nat.prime_of_mem_primeFactors
  have h := int_product_eq_one hL hu Finset.subset_union_right
  have hd : Disjoint S (L.natAbs.primeFactors \ S) :=
    Finset.disjoint_left.mpr fun _ hs ht => (Finset.mem_sdiff.mp ht).2 hs
  have hun : S ∪ L.natAbs.primeFactors = S ∪ (L.natAbs.primeFactors \ S) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hps : p ∈ S <;> simp [hps]
  have hprod : (∏ p ∈ L.natAbs.primeFactors \ S, padicNorm p (L : ℚ)) =
      (∏ p ∈ L.natAbs.primeFactors \ S, (p : ℚ) ^ L.natAbs.factorization p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ ht =>
      norm_factor hL (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1)
  rw [hun, Finset.prod_union hd, hprod, ← mul_assoc] at h
  exact (div_eq_one_iff_eq (by
    exact Finset.prod_ne_zero_iff.mpr fun p hps => pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hps).1).ne_zero)
    )).mp (by rw [div_eq_mul_inv]; exact h)

theorem int_product_ge_one {L : ℤ} {S : Finset ℕ} (hL : L ≠ 0)
    (hp : ∀ p ∈ S, Nat.Prime p) :
    1 ≤ |(L : ℚ)| * (∏ p ∈ S, padicNorm p (L : ℚ)) := by
  rw [int_product_missing hL hp]
  apply Finset.one_le_prod₀
  intro p ht
  apply one_le_pow₀
  exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1).one_le

/-- The full normalization is attained precisely when no prime divisor is missing. -/
theorem int_product_eq_one_iff {L : ℤ} {S : Finset ℕ} (hL : L ≠ 0)
    (hp : ∀ p ∈ S, Nat.Prime p) :
    |(L : ℚ)| * (∏ p ∈ S, padicNorm p (L : ℚ)) = 1 ↔ L.natAbs.primeFactors ⊆ S := by
  refine ⟨?_, int_product_eq_one hL hp⟩
  intro he p hpt
  obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hpt
  by_contra hps
  have hins : ∀ q ∈ insert p S, Nat.Prime q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hpp
    · exact hp q hq
  have hh := int_product_ge_one hL hins
  rw [Finset.prod_insert hps, mul_left_comm, he, mul_one] at hh
  let : Fact p.Prime := ⟨hpp⟩
  exact (not_lt_of_ge hh) ((padicNorm.int_lt_one_iff L).mpr (Int.natCast_dvd.mpr hd))

end Nightfall.GLN.Price

/-! ## FinitePlaces -/

/-! Sharp finite-place bounds for an integral coefficient modulo a rational hyperplane. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι] {A : Submodule ℚ (ι → ℚ)} {w M : ι → ℤ}
  {S : Finset ℕ} {t : ℕ → ℚ}

/-- Each prime may use its own rational representative of the same coefficient. -/
def FiniteBounds (S : Finset ℕ) (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ)
    (t : ℕ → ℚ) : Prop :=
  ∀ p ∈ S, 0 ≤ t p ∧ ∃ r, liftZ M - r ∈ A ∧ ∀ i, padicNorm p (r i) ≤ t p

/-- The integral pairing is a lower bound for every local maximum norm. -/
theorem finite_place_lower {p : ℕ} (hp : Nat.Prime p) (ha : Kills w A)
    {r : ι → ℚ} (hr : liftZ M - r ∈ A) {b : ℚ} (hb : 0 ≤ b)
    (ht : ∀ i, padicNorm p (r i) ≤ b) : padicNorm p (pairZ w M) ≤ b := by
  let : Fact p.Prime := ⟨hp⟩
  have he := ha _ hr
  rw [pair_sub, pair_lift, sub_eq_zero] at he
  rw [he]
  unfold pair
  refine padicNorm.sum_le' (fun i _ => ?_) hb
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (ht i)

/-- In any codimension a matching integral divisor and annihilator suffice
for *exact* finite-place optimization, even with independently chosen shifts. -/
theorem finite_min_of_divisor (hS : ∀ p ∈ S, Nat.Prime p) (ha : Kills w A)
    {z : ι → ℤ} (hz : liftZ M - (pairZ w M : ℚ) • liftZ z ∈ A) :
    IsLeast {v : ℚ | ∃ b, FiniteBounds S A M b ∧ v = ∏ p ∈ S, b p}
      (∏ p ∈ S, padicNorm p (pairZ w M)) := by
  constructor
  · refine ⟨fun p => padicNorm p (pairZ w M), ?_, rfl⟩
    intro p hp
    let : Fact p.Prime := ⟨hS p hp⟩
    refine ⟨padicNorm.nonneg _, _, hz, fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, liftZ, padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
  · rintro _ ⟨b, hb, rfl⟩
    refine Finset.prod_le_prod₀ (fun _ _ => padicNorm.nonneg _) ?_
    intro p hp
    obtain ⟨h, r, hr, ht⟩ := hb p hp
    exact finite_place_lower (hS p hp) ha hr h ht

/-- A single integral representative from Bézout attains all finite-place bounds
at once, even if arbitrary rational shifts are permitted independently. -/
theorem finite_places_simultaneous (ha : Plane A w) (hw : Primitive w) :
    ∃ z : ι → ℤ, liftZ M - liftZ z ∈ A ∧
      ∀ p : ℕ, Nat.Prime p → ∀ i, padicNorm p (liftZ z i) ≤ padicNorm p (pairZ w M) := by
  obtain ⟨u,hu⟩ := hw
  refine ⟨fun i => pairZ w M * u i, (ha _).mpr ?_, ?_⟩
  · have he : liftZ (fun i => pairZ w M * u i) = (pairZ w M : ℚ) • liftZ u := by
      funext i
      simp [liftZ]
    rw [he, pair_sub, pair_smul, pair_lift, pair_lift, hu]
    simp
  · intro p hp i
    let : Fact p.Prime := ⟨hp⟩
    simp only [liftZ, Int.cast_mul, padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)

theorem finite_bounds_le (hS : ∀ p ∈ S, Nat.Prime p) (ha : Plane A w)
    (ht : FiniteBounds S A M t) :
    (∏ p ∈ S, padicNorm p (pairZ w M)) ≤ ∏ p ∈ S, t p := by
  refine Finset.prod_le_prod₀ (fun _ _ => padicNorm.nonneg _) ?_
  intro p hp
  obtain ⟨hb, r, hr, hu⟩ := ht p hp
  exact finite_place_lower (hS p hp) (fun x hx => (ha x).mp hx) hr hb hu

theorem finite_bounds_attain (hS : ∀ p ∈ S, Nat.Prime p) (ha : Plane A w)
    (hw : Primitive w) : FiniteBounds S A M (fun p => padicNorm p (pairZ w M)) := by
  obtain ⟨z,hz,hu⟩ := finite_places_simultaneous (M := M) ha hw
  exact fun p hp => ⟨padicNorm.nonneg _, liftZ z, hz, hu p (hS p hp)⟩

theorem finite_product_min (hS : ∀ p ∈ S, Nat.Prime p) (ha : Plane A w)
    (hw : Primitive w) :
    IsLeast {v : ℚ | ∃ b, FiniteBounds S A M b ∧ v = ∏ p ∈ S, b p}
      (∏ p ∈ S, padicNorm p (pairZ w M)) := by
  refine ⟨⟨_, finite_bounds_attain (M := M) hS ha hw, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact finite_bounds_le hS ha hb

end Nightfall.GLN.Price
end

/-! ## SharpProduct -/

/-! Exact local products for a matching integral test in any codimension. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι] {B W : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {w M : ι → ℤ} {r : ι → ℚ} {S : Finset ℕ} {t : ℕ → ℚ}

/-- Ordinary and finite places may use completely different shifts. -/
def Products (B : ℚ) (S : Finset ℕ) (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) : Set ℚ :=
  {v | ∃ r t, liftZ M - r ∈ A ∧ FiniteBounds S A M t ∧ v = B * mass r * ∏ p ∈ S, t p}

theorem recover_of_product (hS : ∀ p ∈ S, Nat.Prime p) {v : ℚ}
    (hv : v ∈ Products B S A M) (h : v < 1) : Near B A M := by
  obtain ⟨r,t,hr,ht,rfl⟩ := hv
  intro l hl ha
  by_contra hn
  have hle := pair_bound hl r
  rw [preserve ha hr] at hle
  have hp : (∏ p ∈ S, padicNorm p (pairZ l M)) ≤ ∏ p ∈ S, t p := by
    refine Finset.prod_le_prod₀ (fun _ _ => padicNorm.nonneg _) ?_
    intro p hps
    obtain ⟨hb, u, hu, hc⟩ := ht p hps
    exact finite_place_lower (hS p hps) ha hu hb hc
  exact (not_le.mpr h) ((int_product_ge_one hn hS).trans
    (mul_le_mul hle hp (Finset.prod_nonneg fun _ _ => padicNorm.nonneg _)
      ((abs_nonneg _).trans hle)))

/-- A matching test supplies the lower bound for both optimizations. -/
structure Matches (A : Submodule ℚ (ι → ℚ)) (M w : ι → ℤ) (W : ℚ) : Prop where
  kills : Kills w A
  height : Height W w
  pos : 0 < W
  detect : pairZ w M ≠ 0
  ordinary : ∃ r, liftZ M - r ∈ A ∧ mass r = |(pairZ w M : ℚ)| / W
  integral : ∃ z, liftZ M - (pairZ w M : ℚ) • liftZ z ∈ A

theorem plane_matches (ha : Plane A w) (hw : Peak w W) (hp : Primitive w)
    (hn : pairZ w M ≠ 0) : Matches A M w W := by
  obtain ⟨z,hz⟩ := hp
  refine ⟨plane_kills ha, hw.2.1, hw.1, hn, ordinary_attain ha hw M, z, (ha _).mpr ?_⟩
  rw [pair_sub, pair_lift, pair_smul, pair_lift, hz]
  simp

theorem min_product (hB : 0 ≤ B) (hS : ∀ p ∈ S, Nat.Prime p) (hm : Matches A M w W) :
    IsLeast (Products B S A M)
      (B / W * (|(pairZ w M : ℚ)| * ∏ p ∈ S, padicNorm p (pairZ w M))) := by
  obtain ⟨z,hz⟩ := hm.integral
  have hf := finite_min_of_divisor hS hm.kills hz
  have e : B / W * (|(pairZ w M : ℚ)| * ∏ p ∈ S, padicNorm p (pairZ w M)) =
      B * (|(pairZ w M : ℚ)| / W) * ∏ p ∈ S, padicNorm p (pairZ w M) := by ring
  rw [e]
  constructor
  · obtain ⟨r,hr,he⟩ := hm.ordinary
    obtain ⟨t,ht,het⟩ := hf.1
    exact ⟨r,t,hr,ht,by rw [he,het]⟩
  · rintro _ ⟨r,t,hr,ht,rfl⟩
    have hu := pair_bound hm.height r
    rw [preserve hm.kills hr, mul_comm W] at hu
    have hl := (div_le_iff₀ hm.pos).mpr hu
    have hf' : (∏ p ∈ S, padicNorm p (pairZ w M)) ≤ ∏ p ∈ S, t p := hf.2 ⟨t,ht,rfl⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl hB) hf'
      (Finset.prod_nonneg fun _ _ => padicNorm.nonneg _) (mul_nonneg hB (mass_nonneg r))

theorem min_product_missing (hB : 0 ≤ B) (hS : ∀ p ∈ S, Nat.Prime p) (hm : Matches A M w W) :
    IsLeast (Products B S A M)
      (B / W * ∏ p ∈ (pairZ w M).natAbs.primeFactors \ S, (p : ℚ) ^ (pairZ w M).natAbs.factorization p) := by
  rw [← int_product_missing hm.detect hS]
  exact min_product hB hS hm

theorem min_product_full (hB : 0 ≤ B) (hS : ∀ p ∈ S, Nat.Prime p) (hm : Matches A M w W)
    (hc : (pairZ w M).natAbs.primeFactors ⊆ S) :
    IsLeast (Products B S A M) (B / W) := by
  have h := min_product hB hS hm
  rwa [int_product_eq_one hm.detect hS hc, mul_one] at h

theorem matched_iff (hB : 0 ≤ B) (hm : Matches A M w W) :
    Near B A M ↔ B < W := by
  have hS : ∀ p ∈ (pairZ w M).natAbs.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  constructor
  · intro h
    by_contra! hw
    exact hm.detect (h w (fun i => (hm.height i).trans hw) hm.kills)
  · intro h
    exact recover_of_product hS (min_product_full hB hS hm (by intro i hi; exact hi)).1
      ((div_lt_one hm.pos).mpr h)

end Nightfall.GLN.Price
end

/-! ## Saturation -/

/-! Equality conditions for the optimal product. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι] {B W : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {w M : ι → ℤ} {r : ι → ℚ} {S : Finset ℕ} {t : ℕ → ℚ}

theorem saturation (hB : 0 < B) (hW : 0 < W) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : Kills w A) (hw : Height W w) (hn : pairZ w M ≠ 0)
    (hr : liftZ M - r ∈ A) (ht : FiniteBounds S A M t)
    (he : B / W = B * mass r * ∏ p ∈ S, t p) :
    (pairZ w M).natAbs.primeFactors ⊆ S ∧
    mass r = |(pairZ w M : ℚ)| / W ∧
    ∀ p ∈ S, t p = padicNorm p (pairZ w M) := by
  let L := pairZ w M
  let f := fun p => padicNorm p (L : ℚ)
  have hf : ∀ p ∈ S, 0 < f p := by
    intro p hp
    let : Fact p.Prime := ⟨hS p hp⟩
    exact lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero (Int.cast_ne_zero.mpr hn)))
  have hp : 0 < ∏ p ∈ S, f p := Finset.prod_pos hf
  have hft : ∀ p ∈ S, f p ≤ t p := by
    intro p h
    obtain ⟨hb,x,hx,hl⟩ := ht p h
    exact finite_place_lower (hS p h) ha hx hb hl
  have hprod : (∏ p ∈ S, f p) ≤ ∏ p ∈ S, t p :=
    Finset.prod_le_prod₀ (fun p h => (hf p h).le) hft
  have hpos : 0 < |(L : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have harch : |(L : ℚ)| / W ≤ mass r := by
    have hu := pair_bound hw r
    rw [preserve ha hr, mul_comm W] at hu
    exact (div_le_iff₀ hW).mpr hu
  have low : B / W ≤ B * (|(L : ℚ)| / W) * ∏ p ∈ S, f p := by
    calc
      B / W = B / W * 1 := (mul_one _).symm
      _ ≤ B / W * (|(L : ℚ)| * ∏ p ∈ S, f p) :=
        mul_le_mul_of_nonneg_left (int_product_ge_one hn hS) (div_pos hB hW).le
      _ = _ := by ring
  have mid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harch hB.le) hp.le
  have hm : 0 < mass r := (div_pos hpos hW).trans_le harch
  have high := mul_le_mul_of_nonneg_left hprod (mul_pos hB hm).le
  have heq := le_antisymm low ((mid.trans high).trans he.ge)
  have haux : |(L : ℚ)| * (∏ p ∈ S, f p) = 1 := by
    apply mul_left_cancel₀ (div_pos hB hW).ne'
    rw [mul_one]
    refine Eq.trans ?_ heq.symm
    ring
  refine ⟨(int_product_eq_one_iff hn hS).mp haux, ?_, ?_⟩
  · exact le_antisymm (le_of_not_gt (fun hlt =>
      ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hB) hp).trans_le
        (high.trans (he.ge.trans low))).false)) harch
  · intro p hps
    apply le_antisymm _ (hft p hps)
    apply le_of_not_gt
    intro hlt
    have hlt' := Finset.prod_lt_prod₀ hf hft ⟨p,hps,hlt⟩
    exact ((mul_lt_mul_of_pos_left hlt' (mul_pos hB hm)).trans_le
      (he.ge.trans (low.trans mid))).false

end Nightfall.GLN.Price
end

/-! ## Glue -/

/-! Simultaneous integral lifting of finitely many p-integral representatives. -/
noncomputable section
namespace Nightfall.GLN.Price

variable {ι : Type} [Fintype ι] {A : Submodule ℚ (ι → ℚ)} {M : ι → ℤ} {L : ℤ}

private theorem unit_den {p : ℕ} (hp : Nat.Prime p) {x : ℚ}
    (hx : padicNorm p x ≤ 1) : ¬p ∣ x.den := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have hd' := (padicNorm.nat_lt_one_iff x.den).mpr hd
  have hn : padicNorm p x.num < 1 := by
    rw [← x.mul_den_eq_num, padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) hx) hd'
  have hdv := Int.natCast_dvd.mp ((padicNorm.int_lt_one_iff x.num).mp hn)
  exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hdv hd)

private theorem clear_locally {p : ℕ} (hp : Nat.Prime p) {x : ι → ℚ}
    (hx : ∀ i, padicNorm p (x i) ≤ 1) :
    ∃ d : ℕ, ¬p ∣ d ∧ ∃ z : ι → ℤ, (d : ℚ) • x = liftZ z := by
  classical
  let d := ∏ i, (x i).den
  have hd : ∀ s : Finset ι, ¬p ∣ ∏ i ∈ s, (x i).den := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using hp.not_dvd_one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact hp.not_dvd_mul (unit_den hp (hx i)) ih
  have hden : ∀ i, (x i).den ∣ d := fun i =>
    Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  choose a ha using hden
  refine ⟨d,hd Finset.univ,fun i => (a i : ℤ) * (x i).num,?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, liftZ, Int.cast_mul, Int.cast_natCast]
  rw [ha i, Nat.cast_mul, ← (x i).mul_den_eq_num]
  ring

/-- Integers d for which d times the target agrees modulo A with L times
an integral vector. This ideal always contains L. -/
private def multipliers (A : Submodule ℚ (ι → ℚ)) (M : ι → ℤ) (L : ℤ) : Ideal ℤ where
  carrier := {d | ∃ z : ι → ℤ, (d : ℚ) • liftZ M - (L : ℚ) • liftZ z ∈ A}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h : liftZ (0 : ι → ℤ) = 0 := by funext i; simp [liftZ]
    simp [h]
  add_mem' := by
    rintro d e ⟨z,hz⟩ ⟨u,hu⟩
    refine ⟨z+u, ?_⟩
    have h : liftZ (z+u) = liftZ z + liftZ u := by funext i; simp [liftZ]
    rw [Int.cast_add, add_smul, h, smul_add, add_sub_add_comm]
    exact A.add_mem hz hu
  smul_mem' := by
    rintro a d ⟨z,hz⟩
    refine ⟨fun i => a * z i, ?_⟩
    have h : liftZ (fun i => a * z i) = (a : ℚ) • liftZ z := by funext i; simp [liftZ]
    rw [smul_eq_mul, Int.cast_mul, mul_smul, h, smul_comm (L : ℚ) (a : ℚ), ← smul_sub]
    exact A.smul_mem _ hz

open Submodule.IsPrincipal in
/-- Independently chosen local representatives at just the primes dividing L
are enough to find a single integral representative. The sign of L is free. -/
theorem glue_integral (hL : L ≠ 0)
    (hlocal : ∀ p ∈ L.natAbs.primeFactors, ∃ x : ι → ℚ,
      liftZ M - (L : ℚ) • x ∈ A ∧ ∀ i, padicNorm p (x i) ≤ 1) :
    ∃ z : ι → ℤ, liftZ M - (L : ℚ) • liftZ z ∈ A := by
  let D := multipliers A M L
  have hD : L ∈ D := ⟨M, by simp⟩
  let g := generator D
  have hg : g ∣ L := (mem_iff_generator_dvd D).mp hD
  have hone : g.natAbs = 1 := by
    by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    have hpl : p ∈ L.natAbs.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (Int.natAbs_dvd_natAbs.mpr hg), Int.natAbs_ne_zero.mpr hL⟩
    obtain ⟨x,hx,hpi⟩ := hlocal p hpl
    obtain ⟨d,hnd,z,hz⟩ := clear_locally hp hpi
    have hdm : (d : ℤ) ∈ D := by
      refine ⟨z, ?_⟩
      rw [← hz, Int.cast_natCast, smul_comm (L : ℚ) (d : ℚ), ← smul_sub]
      exact A.smul_mem _ hx
    have hgd : g ∣ (d : ℤ) := (mem_iff_generator_dvd D).mp hdm
    exact hnd (hd.trans (by simpa using Int.natAbs_dvd_natAbs.mpr hgd))
  have hg1 : g ∣ (1 : ℤ) := Int.natAbs_dvd_natAbs.mp (by simp [hone])
  have h1 : (1 : ℤ) ∈ D := (mem_iff_generator_dvd D).mpr hg1
  obtain ⟨z,hz⟩ := h1
  exact ⟨z, by simpa using hz⟩

end Nightfall.GLN.Price
end

/-! ## Characterization -/

/-! Exactly when the lower bound from a fixed integer test is attained. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι] {B W : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {w M : ι → ℤ} {S : Finset ℕ}

theorem attain_iff (hB : 0 < B) (hW : 0 < W) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : Kills w A) (hw : Height W w) (hn : pairZ w M ≠ 0) :
    B / W ∈ Products B S A M ↔
      (pairZ w M).natAbs.primeFactors ⊆ S ∧ Matches A M w W := by
  constructor
  · rintro ⟨r,t,hr,ht,he⟩
    obtain ⟨hc,heq,htp⟩ := saturation hB hW hS ha hw hn hr ht he
    refine ⟨hc, ha, hw, hW, hn, ⟨r,hr,heq⟩, glue_integral hn ?_⟩
    intro p hp
    let : Fact p.Prime := ⟨hS p (hc hp)⟩
    obtain ⟨_,y,hy,hby⟩ := ht p (hc hp)
    have hz : (pairZ w M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hpos : 0 < padicNorm p (pairZ w M) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hz))
    refine ⟨fun i => y i / (pairZ w M : ℚ), ?_, fun i => ?_⟩
    · have hh : (pairZ w M : ℚ) • (fun i => y i / (pairZ w M : ℚ)) = y := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rwa [hh]
    · rw [padicNorm.div, div_le_one hpos]
      exact (hby i).trans_eq (htp p (hc hp))
  · rintro ⟨hc,hm⟩
    exact (min_product_full hB.le hS hm hc).1

theorem optimal_iff (hB : 0 < B) (hW : 0 < W) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : Kills w A) (hw : Height W w) (hn : pairZ w M ≠ 0) :
    IsLeast (Products B S A M) (B / W) ↔
      (pairZ w M).natAbs.primeFactors ⊆ S ∧ Matches A M w W :=
  ⟨fun h => (attain_iff hB hW hS ha hw hn).mp h.1,
   fun h => min_product_full hB.le hS h.2 h.1⟩

end Nightfall.GLN.Price
end

/-! ## CollectPowers -/

/-! Packing finitely many local prime powers into one positive integer. -/
namespace Nightfall.GLN.Price

private theorem excluded_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ → ℕ)
    {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (hn : p ∉ S) :
    ¬p ∣ ∏ q ∈ S, q ^ n q := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hp.not_dvd_one
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq]
    refine hp.not_dvd_mul ?_ (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
      (fun h => hn (Finset.mem_insert_of_mem h)))
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_insert_self ..))).mp
      (hp.dvd_of_dvd_pow hd)
    exact hn (Finset.mem_insert.mpr (.inl he))

/-- Each chosen prime sees only its own prescribed power. The product is one
when S is empty and a zero exponent introduces no prime factor. -/
theorem collect_powers {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ → ℕ) :
    ∃ g : ℤ, 0 < g ∧ g.natAbs.primeFactors ⊆ S ∧
      ∀ p ∈ S, padicNorm p (g : ℚ) = padicNorm p ((p : ℚ) ^ n p) := by
  let m := ∏ p ∈ S, p ^ n p
  have hm : 0 < m := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  refine ⟨(m : ℤ), by exact_mod_cast hm, ?_, ?_⟩
  · intro p hp
    have hh : p ∈ m.primeFactors := by simpa using hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hh
    by_contra hn
    exact excluded_prime hpp n hS hn hd
  · intro p hp
    let : Fact p.Prime := ⟨hS p hp⟩
    have hother : ¬p ∣ ∏ q ∈ S.erase p, q ^ n q :=
      excluded_prime (hS p hp) n (fun q hq => hS q (Finset.mem_of_mem_erase hq))
        (Finset.notMem_erase _ _)
    have hmul : m = p ^ n p * ∏ q ∈ S.erase p, q ^ n q :=
      (Finset.mul_prod_erase S (fun q => q ^ n q) hp).symm
    rw [Int.cast_natCast, hmul, Nat.cast_mul, Nat.cast_pow, padicNorm.mul,
      (padicNorm.nat_eq_one_iff _).mpr hother, mul_one]

end Nightfall.GLN.Price

/-! ## LocalPowers -/

/-! A feasible finite-place bound can be tightened to the norm of a prime power. -/
namespace Nightfall.GLN.Price

theorem norm_prime_power {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    padicNorm p ((p : ℚ)^n) = (p : ℚ)^(-(n : ℤ)) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [zpow_neg, zpow_natCast]
  induction n with
  | zero => rw [pow_zero, padicNorm.one, inv_one]
  | succ n ih =>
    rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

/-- For a nonzero quotient class, each allowed local bound admits a prime-power
tightening. Above one the integral target itself gives a bound of one. Below one
a nonzero coordinate of largest norm gives the required exponent. -/
theorem local_power {ι : Type} [Fintype ι] {A : Submodule ℚ (ι → ℚ)}
    {M : ι → ℤ} {p : ℕ} {b : ℚ} (hp : Nat.Prime p) (hout : liftZ M ∉ A)
    (hb : 0 ≤ b) (hex : ∃ r, liftZ M - r ∈ A ∧ ∀ i, padicNorm p (r i) ≤ b) :
    ∃ n : ℕ, padicNorm p ((p : ℚ)^n) ≤ b ∧
      ∃ u, liftZ M - u ∈ A ∧ ∀ i, padicNorm p (u i) ≤ padicNorm p ((p : ℚ)^n) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rcases le_or_gt 1 b with h | h
  · refine ⟨0, ?_, liftZ M, ?_, ?_⟩
    · rwa [pow_zero, padicNorm.one]
    · rw [sub_self]
      exact A.zero_mem
    · intro i
      rw [pow_zero, padicNorm.one]
      exact padicNorm.of_int _
  obtain ⟨r, hr, hbound⟩ := hex
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra! hz
    have he : r = 0 := funext hz
    rw [he, sub_zero] at hr
    exact hout hr
  rcases hb.eq_or_lt with he | _
  · have hj0 := le_antisymm ((hbound j).trans_eq he.symm) (padicNorm.nonneg _)
    exact (padicNorm.ne_zero hj hj0).elim
  obtain ⟨k, _, hmax⟩ := Finset.univ.exists_max_image (fun i => padicNorm p (r i))
    ⟨j, Finset.mem_univ _⟩
  have hk : r k ≠ 0 := by
    intro hk0
    have hle : padicNorm p (r j) ≤ padicNorm p (r k) := hmax j (Finset.mem_univ _)
    rw [hk0, padicNorm.zero] at hle
    exact padicNorm.ne_zero hj (le_antisymm hle (padicNorm.nonneg _))
  obtain ⟨z, hz⟩ := padicNorm.values_discrete (p := p) hk
  have hzt : (p : ℚ) ^ (-z) < 1 := by
    rw [← hz]
    exact lt_of_le_of_lt (hbound k) h
  have hzn : -z < 0 := (zpow_lt_one_iff_right₀ (by exact_mod_cast hp.one_lt : (1:ℚ) < p)).mp hzt
  have he : padicNorm p ((p : ℚ)^z.toNat) = padicNorm p (r k) := by
    rw [norm_prime_power hp, Int.toNat_of_nonneg (by omega : 0 ≤ z), hz]
  refine ⟨z.toNat, ?_, r, hr, ?_⟩
  · rw [he]
    exact hbound k
  · intro i
    rw [he]
    exact hmax i (Finset.mem_univ _)

end Nightfall.GLN.Price

/-! ## Reduction -/

/-! Equivalence of independent local choices and a single supported integer divisor. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι : Type} [Fintype ι] {B : ℚ} {A : Submodule ℚ (ι → ℚ)}
  {M z : ι → ℤ} {g : ℤ} {r : ι → ℚ} {S : Finset ℕ} {t : ℕ → ℚ}

/-- For the same ordinary residual, one supported divisor costs at most the local product. -/
theorem compress_finite (hS : ∀ p ∈ S, Nat.Prime p) (hout : liftZ M ∉ A)
    (ht : FiniteBounds S A M t) :
    ∃ (g : ℤ) (z : ι → ℤ), 0 < g ∧ g.natAbs.primeFactors ⊆ S ∧
      liftZ M - (g : ℚ) • liftZ z ∈ A ∧ 1 / (g : ℚ) ≤ ∏ p ∈ S, t p := by
  classical
  have hs : ∀ p : ℕ, ∃ n : ℕ, p ∈ S →
      padicNorm p ((p : ℚ)^n) ≤ t p ∧
      ∃ u, liftZ M - u ∈ A ∧ ∀ i, padicNorm p (u i) ≤ padicNorm p ((p : ℚ)^n) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨n,hn⟩ := local_power (hS p hp) hout (ht p hp).1 (ht p hp).2
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  choose n hn using hs
  obtain ⟨g,hg,hc,he⟩ := collect_powers hS n
  have hgq : (0 : ℚ) < g := by exact_mod_cast hg
  obtain ⟨z,hz⟩ : ∃ z, liftZ M - (g : ℚ) • liftZ z ∈ A := by
    refine glue_integral hg.ne' ?_
    intro p hp
    have hm := hc hp
    let : Fact p.Prime := ⟨hS p hm⟩
    obtain ⟨u,hu,hbound⟩ := (hn p hm).2
    refine ⟨fun i => u i / (g : ℚ), ?_, fun i => ?_⟩
    · have heq : (g : ℚ) • (fun i => u i / (g : ℚ)) = u := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rwa [heq]
    · have hpos : 0 < padicNorm p (g : ℚ) :=
        lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hgq.ne'))
      rw [padicNorm.div, div_le_one hpos, he p hm]
      exact hbound i
  refine ⟨g,z,hg,hc,hz,?_⟩
  have heq := int_product_eq_one hg.ne' hS hc
  rw [abs_of_pos hgq, mul_comm] at heq
  rw [← (eq_div_iff hgq.ne').mpr heq]
  refine Finset.prod_le_prod₀ (fun _ _ => padicNorm.nonneg _) (fun p hp => ?_)
  rw [he p hp]
  exact (hn p hp).1

/-- Every supported divisor is realized by a single common integral residual
used at all finite places. The ordinary residual may be different. -/
theorem product_of_shift (B : ℚ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hs : Shifts A M r g z) (hc : g.natAbs.primeFactors ⊆ S) :
    B * mass r / (g : ℚ) ∈ Products B S A M := by
  have hgq : (0 : ℚ) < g := by exact_mod_cast hs.1
  refine ⟨r,fun p => padicNorm p (g : ℚ),hs.2.1,?_,?_⟩
  · intro p hp
    let : Fact p.Prime := ⟨hS p hp⟩
    refine ⟨padicNorm.nonneg _,_,hs.2.2,fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, liftZ, padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
  · have heq := int_product_eq_one hs.1.ne' hS hc
    rw [abs_of_pos hgq, mul_comm] at heq
    rw [div_eq_iff hgq.ne', mul_assoc, heq, mul_one]

/-- No loss at any budget. This compares actual values, without assuming
that a minimizer exists. -/
theorem compress_product {v : ℚ} (hB : 0 ≤ B) (hS : ∀ p ∈ S, Nat.Prime p)
    (hv : v ∈ Products B S A M) :
    ∃ r g z, Shifts A M r g z ∧ g.natAbs.primeFactors ⊆ S ∧
      B * mass r / (g : ℚ) ≤ v := by
  obtain ⟨x,t,hx,ht,rfl⟩ := hv
  by_cases hin : liftZ M ∈ A
  · refine ⟨0,1,M,⟨by decide,by simpa using hin,by simp⟩,by simp,?_⟩
    have hh := mul_nonneg (mul_nonneg hB (mass_nonneg x))
      (Finset.prod_nonneg (s := S) (f := t) fun p hp => (ht p hp).1)
    simpa [show mass (0 : ι → ℚ) = 0 by simp [mass]] using hh
  · obtain ⟨g,z,hg,hc,hz,hle⟩ := compress_finite hS hin ht
    refine ⟨x,g,z,⟨hg,hx,hz⟩,hc,?_⟩
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg hB (mass_nonneg x))

theorem product_iff_shift {T : ℚ} (hB : 0 ≤ B) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∃ v ∈ Products B S A M, v < T) ↔
      ∃ r g z, Shifts A M r g z ∧ g.natAbs.primeFactors ⊆ S ∧ B * mass r < T * g := by
  constructor
  · rintro ⟨v,hv,hl⟩
    obtain ⟨r,g,z,hs,hc,he⟩ := compress_product hB hS hv
    exact ⟨r,g,z,hs,hc,(div_lt_iff₀ (by exact_mod_cast hs.1 : (0:ℚ) < g)).mp (he.trans_lt hl)⟩
  · rintro ⟨r,g,z,hs,hc,he⟩
    exact ⟨_,product_of_shift B hS hs hc,
      (div_lt_iff₀ (by exact_mod_cast hs.1 : (0:ℚ) < g)).mpr he⟩

end Nightfall.GLN.Price
end

/-! ## Pricing -/

/-! Finite offers, arbitrary ordered prices. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [LinearOrder α]
  {F : κ → ι → ℤ} {c : κ → α} {M l : ι → ℤ}
  {C : α} {B W : ℚ} {r : ι → ℚ} {g : ℤ} {z : ι → ℤ}

def Pool (F : κ → ι → ℤ) (c : κ → α) (C : α) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ {x | ∃ k, c k ≤ C ∧ liftZ (F k) = x}

def Exact (B : ℚ) (F : κ → ι → ℤ) (c : κ → α) (M : ι → ℤ) (C : α) : Prop :=
  Near B (Pool F c C) M ∧ ∀ D < C, ¬ Near B (Pool F c D) M

omit [Fintype ι] [Fintype κ] in
theorem offer_mem (F : κ → ι → ℤ) {k : κ} (hk : c k ≤ C) :
    liftZ (F k) ∈ Pool F c C := Submodule.subset_span ⟨k,hk,rfl⟩

omit [Fintype κ] in
theorem kills_iff : Kills l (Pool F c C) ↔ ∀ k, c k ≤ C → pairZ l (F k) = 0 := by
  constructor
  · intro h k hk
    simpa using h _ (offer_mem F hk)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,hk,rfl⟩ := hx
      simp [h k hk]
    | zero => simp [pair]
    | add x y _ _ hx hy =>
      unfold pair at *
      simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx => rw [pair_smul, hx, mul_zero]

omit [Fintype κ] in
theorem exact_of_lower (hu : Near B (Pool F c C) M) (hl : Height B l)
    (hn : pairZ l M ≠ 0) (hd : ∀ k, c k < C → pairZ l (F k) = 0) :
    Exact B F c M C := by
  refine ⟨hu, fun D hD h => hn (h l hl (kills_iff.mpr ?_))⟩
  exact fun k hk => hd k (lt_of_le_of_lt hk hD)

omit [Fintype κ] in
theorem exact_of_shifts (hs : Shifts (Pool F c C) M r g z) (h : B * mass r < g)
    (hl : Height B l) (hn : pairZ l M ≠ 0)
    (hd : ∀ k, c k < C → pairZ l (F k) = 0) : Exact B F c M C :=
  exact_of_lower (recover_of_shifts hs h) hl hn hd

/- Every detecting test must be detected by some affordable offer. -/
omit [Fintype κ] in
theorem near_iff_hit :
    Near B (Pool F c C) M ↔ ∀ l, Height B l → pairZ l M ≠ 0 →
      ∃ k, c k ≤ C ∧ pairZ l (F k) ≠ 0 := by
  constructor
  · intro h l hl hn
    by_contra he
    apply hn
    exact h l hl (kills_iff.mpr (fun k hk => Classical.byContradiction fun hd => he ⟨k,hk,hd⟩))
  · intro h l hl ha
    by_contra hn
    obtain ⟨k,hk,hd⟩ := h l hl hn
    exact hd (kills_iff.mp ha k hk)

/-- The lower certificate is necessary as well as sufficient, including tied offers
and an empty cheaper prefix when the price scale has no bottom. -/
theorem exact_iff [NoMinOrder α] :
    Exact B F c M C ↔ Near B (Pool F c C) M ∧
      ∃ l, Height B l ∧ pairZ l M ≠ 0 ∧ ∀ k, c k < C → pairZ l (F k) = 0 := by
  classical
  refine ⟨fun h => ⟨h.1, ?_⟩, ?_⟩
  · let s := Finset.univ.filter (fun k => c k < C)
    obtain ⟨D,hD,hmax⟩ : ∃ D, D < C ∧ ∀ k, c k < C → c k ≤ D := by
      by_cases hs : s.Nonempty
      · obtain ⟨k,hk,hm⟩ := s.exists_max_image c hs
        exact ⟨c k,(Finset.mem_filter.mp hk).2,fun j hj =>
          hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
      obtain ⟨D,hD⟩ := exists_lt C
      exact ⟨D,hD,fun k hk => False.elim (hs ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩)⟩
    have hh := h.2 D hD
    unfold Near at hh
    push Not at hh
    obtain ⟨l,hl,ha,hn⟩ := hh
    exact ⟨l,hl,hn,fun k hk => kills_iff.mp ha k (hmax k hk)⟩
  · rintro ⟨hu,l,hl,hn,hd⟩
    exact exact_of_lower hu hl hn hd

end Nightfall.GLN.Price
end

/-! ## Bridge -/

/-! Integral tests allow arbitrary real test heights to be rounded down. -/
noncomputable section
namespace Nightfall.GLN.Price
variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]

def flat (M : Matrix α β ℤ) : α × β → ℤ := fun i => M i.1 i.2

def offered (F : κ → Matrix α β ℤ) (c : κ → ℝ) (C : ℝ) : Finset (Matrix α β ℤ) := by
  classical
  exact (Finset.univ.filter (fun k => c k ≤ C)).image F

theorem mem_offered {F : κ → Matrix α β ℤ} {c : κ → ℝ} {C : ℝ} {f : Matrix α β ℤ} :
    f ∈ offered F c C ↔ ∃ k, c k ≤ C ∧ F k = f := by
  classical
  simp [offered]

theorem matrix_pair_eq (l M : Matrix α β ℤ) :
    pairZ (flat l) (flat M) = matrixPair l M := by
  simp [pairZ, flat, matrixPair, Fintype.sum_prod_type]

omit [Fintype α] [Fintype β] in
theorem height_iff (H : ℝ) (l : Matrix α β ℤ) :
    Height (⌊H⌋ : ℚ) (flat l) ↔ BddMatrix H l := by
  have aux (n : ℤ) : |(n : ℚ)| ≤ (⌊H⌋ : ℚ) ↔ |(n : ℝ)| ≤ H := by
    rw [← Int.cast_abs, Int.cast_le, Int.le_floor, Int.cast_abs]
  simp only [Height, flat, BddMatrix, Prod.forall, aux]

variable {F : κ → Matrix α β ℤ} {c : κ → ℝ} {C H : ℝ} {M : Matrix α β ℤ}

theorem matrix_iff :
    NearMatrix H (offered F c C) M ↔ Near (⌊H⌋ : ℚ) (Pool (flat ∘ F) c C) (flat M) := by
  constructor
  · intro h l hl ha
    let L : Matrix α β ℤ := Matrix.of (fun i j => l (i,j))
    have he : flat L = l := by funext i; rfl
    rw [← he, matrix_pair_eq]
    apply h L ((height_iff H L).mp (he.symm ▸ hl))
    intro f hf
    obtain ⟨k,hk,rfl⟩ := mem_offered.mp hf
    rw [← matrix_pair_eq, he]
    exact kills_iff.mp ha k hk
  · intro h L hl ha
    rw [← matrix_pair_eq]
    refine h (flat L) ((height_iff H L).mpr hl) (kills_iff.mpr ?_)
    intro k hk
    rw [Function.comp_apply, matrix_pair_eq]
    exact ha _ (mem_offered.mpr ⟨k,hk,rfl⟩)

theorem matrix_product {S : Finset ℕ} {v : ℚ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hv : v ∈ Products (⌊H⌋ : ℚ) S (Pool (flat ∘ F) c C) (flat M)) (h : v < 1) :
    NearMatrix H (offered F c C) M :=
  matrix_iff.mpr (recover_of_product hS hv h)

theorem exact_matrix_iff :
    IsLeast {D | NearMatrix H (offered F c D) M} C ↔
      Exact (⌊H⌋ : ℚ) (flat ∘ F) c (flat M) C := by
  constructor
  · intro h
    exact ⟨matrix_iff.mp h.1, fun _ hD hN => (not_le.mpr hD) (h.2 (matrix_iff.mpr hN))⟩
  · intro h
    exact ⟨matrix_iff.mpr h.1, fun D hD => le_of_not_gt (fun hlt => h.2 D hlt (matrix_iff.mp hD))⟩

/-- Any finite dictionary drawn from the pool obeys the same lower bound. -/
theorem exact_dictionary_iff :
    IsLeast {D | ∃ G : Finset (Matrix α β ℤ), G ⊆ offered F c D ∧ NearMatrix H G M} C ↔
      Exact (⌊H⌋ : ℚ) (flat ∘ F) c (flat M) C := by
  rw [← exact_matrix_iff]
  have e : {D | ∃ G : Finset (Matrix α β ℤ), G ⊆ offered F c D ∧ NearMatrix H G M} =
      {D | NearMatrix H (offered F c D) M} := by
    ext D
    constructor
    · rintro ⟨G,hG,h⟩ L hl ha
      exact h L hl fun f hf => ha f (hG hf)
    · exact fun h => ⟨_,Finset.Subset.refl _,h⟩
  rw [e]

end Nightfall.GLN.Price
end

/-! ## PriceExample -/

/-! A concrete price jump and strict comparison with independent deletion at each place. -/
noncomputable section
namespace Nightfall.GLN.Price.Example

def F : Fin 5 → Fin 3 → ℤ :=
  ![![2,1,0], ![0,2,1], ![1,0,0], ![0,1,0], ![0,0,1]]

def c : Fin 5 → ℚ := ![1,2,3,3,3]

def M : Fin 3 → ℤ := ![2,0,0]

def r : Fin 3 → ℚ := ![0,0,1/2]

def w : Fin 3 → ℤ := ![1,-2,4]

def u : Fin 3 → ℤ := ![1,-2,0]

theorem displayed_shifts : Shifts (Pool F c 2) M r 2 (F 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · have he : liftZ M - r = liftZ (F 0) - (1/2 : ℚ) • liftZ (F 1) := by
      funext i
      fin_cases i <;> norm_num [liftZ, M, F, r]
    rw [he]
    exact (Pool F c 2).sub_mem (offer_mem F (k := 0) (by norm_num [c]))
      ((Pool F c 2).smul_mem _ (offer_mem F (k := 1) (by norm_num [c])))
  · have he : liftZ M = ((2 : ℤ) : ℚ) • liftZ (F 2) := by
      funext i
      fin_cases i <;> norm_num [liftZ, M, F]
    rw [he, sub_self]
    exact (Pool F c 2).zero_mem

theorem ratio : 3 * mass r / 2 = 3 / 4 := by
  norm_num [mass, r, Fin.sum_univ_succ]

theorem exact_three : Exact 3 F c M 2 := by
  refine exact_of_shifts (l := u) displayed_shifts ?_ ?_ ?_ ?_
  · norm_num [mass, r, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [u]
  · norm_num [pairZ, M, u, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [pairZ, F, u, c, Fin.sum_univ_succ]

theorem exact_four : Exact 4 F c M 3 := by
  refine exact_of_lower (l := w) ?_ ?_ ?_ ?_
  · intro l _ hl
    have ht := kills_iff.mp hl 2 (by norm_num [c])
    have h : pairZ l M = 2 * pairZ l (F 2) := by
      norm_num [pairZ, M, F, Fin.sum_univ_succ]
      ring
    rw [h, ht, mul_zero]
  · intro i
    fin_cases i <;> norm_num [w]
  · norm_num [pairZ, M, w, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [pairZ, F, w, c, Fin.sum_univ_succ]

/-- A Boolean selects whether a summand is removed from the aggregate. -/
def leftover (a b : Bool) : Fin 3 → ℚ :=
  liftZ M - (if a then liftZ (F 0) else 0) - (if b then liftZ (F 1) else 0)

theorem mass_delete (a b : Bool) : 1 ≤ mass (leftover a b) := by
  cases a <;> cases b <;> norm_num [mass, leftover, liftZ, M, F, Fin.sum_univ_succ]

theorem norm_two : padicNorm 2 (2 : ℚ) = 1 / 2 := by
  simpa using (padicNorm.padicNorm_p (p := 2) (by decide))

/-- The displayed rational shift at infinity and no shift at 2 give 3/4. -/
theorem displayed_product :
    (∀ i, padicNorm 2 (liftZ M i) ≤ 1/2) ∧ 3 * mass r * (1/2) = 3/4 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [liftZ, M, norm_two, -padicNorm.eq_zpow_of_ne_zero]
  · norm_num [mass, r, Fin.sum_univ_succ]

theorem local_delete (a b : Bool) (t : ℚ)
    (ht : ∀ i, padicNorm 2 (leftover a b i) ≤ t) : 1 / 2 ≤ t := by
  cases b
  · cases a
    · simpa [leftover, liftZ, M, norm_two, -padicNorm.eq_zpow_of_ne_zero] using ht 0
    · have h : 1 ≤ t := by simpa [leftover, liftZ, M, F, padicNorm.one] using ht 1
      exact le_trans (by norm_num) h
  · have h : 1 ≤ t := by
      cases a <;> simpa [leftover, liftZ, M, F, padicNorm.one] using ht 2
    exact le_trans (by norm_num) h

/-- Even allowing the two places to remove different subsets, the optimum is 3/2. -/
theorem deletion_min :
    IsLeast {v : ℚ | ∃ (a b a' b' : Bool) (t : ℚ),
      (∀ i, padicNorm 2 (leftover a' b' i) ≤ t) ∧ v = 3 * mass (leftover a b) * t} (3/2) := by
  constructor
  · refine ⟨true, false, false, false, 1/2, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [leftover, liftZ, M, norm_two, -padicNorm.eq_zpow_of_ne_zero]
    · norm_num [mass, leftover, liftZ, M, F, Fin.sum_univ_succ]
  · rintro v ⟨a,b,a',b',t,ht,rfl⟩
    have h := mul_le_mul_of_nonneg_right (mass_delete a b)
      (show 0 ≤ t from le_trans (by norm_num) (local_delete a' b' t ht))
    linarith [local_delete a' b' t ht]

end Nightfall.GLN.Price.Example
end

/-! ## ExactExamples -/

/-! The two nontrivial prices have matching integral tests, including the line of
codimension two. This computes the full price curve for rational heights at least one. -/
noncomputable section
namespace Nightfall.GLN.Price.Example

theorem line_at_one (x : Fin 3 → ℚ) :
    x ∈ Pool F c 1 ↔ x 0 = 2 * x 1 ∧ x 2 = 0 := by
  constructor
  · intro hx
    have h₁ : Kills u (Pool F c 1) := by
      apply kills_iff.mpr
      intro i
      fin_cases i <;> norm_num [pairZ, u, F, c, Fin.sum_univ_succ]
    have h₂ : Kills ![0,0,1] (Pool F c 1) := by
      apply kills_iff.mpr
      intro i
      fin_cases i <;> norm_num [pairZ, F, c, Fin.sum_univ_succ]
    have ha := h₁ x hx
    have hb := h₂ x hx
    norm_num [pair, u, Fin.sum_univ_succ] at ha hb
    exact ⟨by linarith, hb⟩
  · rintro ⟨ha,hb⟩
    have he : x = x 1 • liftZ (F 0) := by
      funext i
      fin_cases i <;> norm_num [F, liftZ] <;> linarith
    exact he.symm ▸ (Pool F c 1).smul_mem (x 1) (offer_mem F (k := 0) (by norm_num [c]))

theorem plane_at_two : Plane (Pool F c 2) w := by
  intro x
  constructor
  · have hk : Kills w (Pool F c 2) := by
      apply kills_iff.mpr
      intro i
      fin_cases i <;> norm_num [pairZ, w, F, c, Fin.sum_univ_succ]
    exact hk x
  · intro hx
    norm_num [pair, w, Fin.sum_univ_succ] at hx
    have he : x = (x 0 / 2) • liftZ (F 0) + (x 2) • liftZ (F 1) := by
      funext i
      fin_cases i <;> norm_num [F, liftZ]
      linarith
    rw [he]
    exact (Pool F c 2).add_mem
      ((Pool F c 2).smul_mem _ (offer_mem F (k := 0) (by norm_num [c])))
      ((Pool F c 2).smul_mem _ (offer_mem F (k := 1) (by norm_num [c])))

theorem match_one : Matches (Pool F c 1) M u 2 := by
  refine ⟨?_, ?_, by norm_num, ?_, ⟨![0,-1,0],?_,?_⟩, ⟨F 2,?_⟩⟩
  · apply kills_iff.mpr
    intro i
    fin_cases i <;> norm_num [pairZ, u, F, c, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [u]
  · norm_num [pairZ, u, M, Fin.sum_univ_succ]
  · rw [line_at_one]
    norm_num [liftZ, M]
  · norm_num [mass, pairZ, u, M, Fin.sum_univ_succ]
  · rw [line_at_one]
    norm_num [pairZ, u, liftZ, M, F, Fin.sum_univ_succ]

theorem match_two : Matches (Pool F c 2) M w 4 := by
  refine ⟨plane_kills plane_at_two, ?_, by norm_num, ?_,
    ⟨r,displayed_shifts.2.1,?_⟩, ⟨F 2,?_⟩⟩
  · intro i
    fin_cases i <;> norm_num [w]
  · norm_num [pairZ, w, M, Fin.sum_univ_succ]
  · norm_num [mass, r, pairZ, w, M, Fin.sum_univ_succ]
  · rw [show pairZ w M = 2 by norm_num [pairZ, w, M, Fin.sum_univ_succ]]
    exact displayed_shifts.2.2

private theorem prime_two_set : ∀ p ∈ ({2} : Finset ℕ), Nat.Prime p := by
  intro p hp
  rw [Finset.mem_singleton] at hp
  exact hp ▸ Nat.prime_two

theorem product_one : IsLeast (Products 3 {2} (Pool F c 1) M) (3/2) := by
  have h := min_product (B := 3) (by norm_num) prime_two_set match_one
  convert h using 1
  norm_num [pairZ, M, u, Fin.sum_univ_succ, norm_two, -padicNorm.eq_zpow_of_ne_zero]

theorem product_two : IsLeast (Products 3 {2} (Pool F c 2) M) (3/4) := by
  have h := min_product (B := 3) (by norm_num) prime_two_set match_two
  convert h using 1
  norm_num [pairZ, M, w, Fin.sum_univ_succ, norm_two, -padicNorm.eq_zpow_of_ne_zero]

theorem product_two_empty : IsLeast (Products 3 ∅ (Pool F c 2) M) (3/2) := by
  have h := min_product (B := 3) (S := ∅) (by norm_num) (by simp) match_two
  convert h using 1
  norm_num [pairZ, M, w, Fin.sum_univ_succ]

/-- All rational heights from one upward, including both transition points. -/
theorem price_curve {B : ℚ} (hB : 1 ≤ B) :
    Exact B F c M (if B < 2 then 1 else if B < 4 then 2 else 3) := by
  have hb : 0 ≤ B := by linarith
  split
  next h =>
    refine exact_of_lower (l := F 2) ((matched_iff hb match_one).mpr h) ?_ ?_ ?_
    · intro i
      fin_cases i <;> norm_num [F] <;> linarith
    · norm_num [pairZ, F, M, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [c]
  next h =>
    split
    next h' =>
      refine exact_of_lower (l := u) ((matched_iff hb match_two).mpr h') ?_ match_one.detect ?_
      · exact fun i => (match_one.height i).trans (le_of_not_gt h)
      · intro i
        fin_cases i <;> norm_num [pairZ, F, u, c, Fin.sum_univ_succ]
    next h' =>
      refine exact_of_lower (l := w) ?_ ?_ match_two.detect ?_
      · intro l _ hl
        have ht := kills_iff.mp hl 2 (by norm_num [c])
        have hM : pairZ l M = 2 * pairZ l (F 2) := by
          norm_num [pairZ, M, F, Fin.sum_univ_succ]
          ring
        rw [hM, ht, mul_zero]
      · exact fun i => (match_two.height i).trans (le_of_not_gt h')
      · intro i
        fin_cases i <;> norm_num [pairZ, F, w, c, Fin.sum_univ_succ]

end Nightfall.GLN.Price.Example
end

/-! ## IterationLimit -/

/-! A six-coordinate obstruction to iterating the rational shift and divisibility rule. -/
noncomputable section
namespace Nightfall.GLN.Price.IterationLimit

def rowX : Fin 6 → ℤ := ![8,-4,1,0,4,0]
def rowY : Fin 6 → ℤ := ![4,8,0,1,0,4]

def f₁ : Fin 6 → ℤ := ![1,0,0,0,-2,-1]
def f₂ : Fin 6 → ℤ := ![0,1,0,0,1,-2]
def f₃ : Fin 6 → ℤ := ![0,0,-4,0,1,0]
def f₄ : Fin 6 → ℤ := ![0,0,0,-4,0,1]

private theorem pair_add' (u : Fin 6 → ℤ) (x y : Fin 6 → ℚ) :
    pair u (x + y) = pair u x + pair u y := by
  simp [pair, mul_add, Finset.sum_add_distrib]

/-- The rational kernel of the two displayed integer rows. -/
def A : Submodule ℚ (Fin 6 → ℚ) where
  carrier := {x | pair rowX x = 0 ∧ pair rowY x = 0}
  zero_mem' := by simp [pair]
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by rw [pair_add', hx, hy, add_zero], by rw [pair_add', hx', hy', add_zero]⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    exact ⟨by rw [pair_smul, hx, mul_zero], by rw [pair_smul, hx', mul_zero]⟩

theorem mem_iff (x : Fin 6 → ℚ) : x ∈ A ↔ pair rowX x = 0 ∧ pair rowY x = 0 := Iff.rfl

theorem witnesses_mem :
    liftZ f₁ ∈ A ∧ liftZ f₂ ∈ A ∧ liftZ f₃ ∈ A ∧ liftZ f₄ ∈ A := by
  norm_num [mem_iff, pair_lift, pairZ, Fin.sum_univ_succ, f₁, f₂, f₃, f₄, rowX, rowY]

/-- All four paid vectors have entries of magnitude at most four. -/
theorem witnesses_small :
    Height 4 f₁ ∧ Height 4 f₂ ∧ Height 4 f₃ ∧ Height 4 f₄ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> norm_num [f₁, f₂, f₃, f₄]

theorem witnesses_span :
    A = Submodule.span ℚ {liftZ f₁, liftZ f₂, liftZ f₃, liftZ f₄} := by
  obtain ⟨m₁,m₂,m₃,m₄⟩ := witnesses_mem
  apply le_antisymm
  · intro x hx
    obtain ⟨hX,hY⟩ := (mem_iff x).mp hx
    norm_num [pair, rowX, rowY, Fin.sum_univ_succ] at hX hY
    let D := Submodule.span ℚ {liftZ f₁, liftZ f₂, liftZ f₃, liftZ f₄}
    have hd₁ : liftZ f₁ ∈ D := Submodule.subset_span (by simp)
    have hd₂ : liftZ f₂ ∈ D := Submodule.subset_span (by simp)
    have hd₃ : liftZ f₃ ∈ D := Submodule.subset_span (by simp)
    have hd₄ : liftZ f₄ ∈ D := Submodule.subset_span (by simp)
    have he : x = x 0 • liftZ f₁ + x 1 • liftZ f₂ +
        (x 4 + 2*x 0 - x 1) • liftZ f₃ + (x 5 + x 0 + 2*x 1) • liftZ f₄ := by
      funext i
      fin_cases i <;> norm_num [liftZ,f₁,f₂,f₃,f₄] <;> linarith
    rw [he]
    exact D.add_mem (D.add_mem (D.add_mem (D.smul_mem _ hd₁) (D.smul_mem _ hd₂))
      (D.smul_mem _ hd₃)) (D.smul_mem _ hd₄)
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- Every integral test of height at most seven annihilating A is zero. -/
theorem small_test_zero {w : Fin 6 → ℤ} (hb : Height 7 w) (ha : Kills w A) : w = 0 := by
  obtain ⟨m₁,m₂,m₃,m₄⟩ := witnesses_mem
  have van : ∀ x, liftZ x ∈ A → pairZ w x = 0 := by
    intro x hx
    have h := ha _ hx
    rw [pair_lift] at h
    exact_mod_cast h
  have h₁ := van f₁ m₁
  have h₂ := van f₂ m₂
  have h₃ := van f₃ m₃
  have h₄ := van f₄ m₄
  norm_num [pairZ,f₁,f₂,f₃,f₄,Fin.sum_univ_succ] at h₁ h₂ h₃ h₄
  have b₁ : |w 0| ≤ 7 := by exact_mod_cast hb 0
  have b₂ : |w 1| ≤ 7 := by exact_mod_cast hb 1
  rw [abs_le] at b₁ b₂
  have hu : w 2 = 0 ∧ w 3 = 0 := by omega
  funext i
  fin_cases i <;> norm_num <;> omega

theorem near_seven (M : Fin 6 → ℤ) : Near 7 A M := by
  intro w hb ha
  rw [small_test_zero hb ha]
  simp [pairZ]

/-- After applying the two-by-two matrix with rows (2,1) and (−1,2),
each transformed column has ordinary mass at most twenty. -/
theorem transformed_bound (r : Fin 6 → ℚ) :
    |2 * pair rowX r + pair rowY r| + |-pair rowX r + 2 * pair rowY r| ≤ 20 * mass r := by
  let c : Fin 6 → ℚ := fun i => 2 * (rowX i : ℚ) + rowY i
  let d : Fin 6 → ℚ := fun i => -(rowX i : ℚ) + 2 * (rowY i : ℚ)
  have hcol : ∀ i, |c i| + |d i| ≤ 20 := by
    intro i
    fin_cases i <;> norm_num [c,d,rowX,rowY]
  have h₁ : 2 * pair rowX r + pair rowY r = ∑ i, c i * r i := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [c]; ring
  have h₂ : -pair rowX r + 2 * pair rowY r = ∑ i, d i * r i := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [d]; ring
  rw [h₁,h₂]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  unfold mass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (hcol i) (abs_nonneg _)

private theorem transformed_nonzero (a b : ℤ) (hn : ¬ (a = 0 ∧ b = 0)) :
    (3 : ℚ) ≤ |2 * (a : ℚ) + b| + |-(a : ℚ) + 2 * b| := by
  have h₁ := (abs_le.mp (le_refl |2*a + b|))
  have h₂ := (abs_le.mp (le_refl |-a + 2*b|))
  have hi : 3 ≤ |2*a + b| + |-a + 2*b| := by omega
  exact_mod_cast hi

/-- Every integral direction outside A misses the shift criterion by a
strict uniform factor. The conclusion applies to every proposed auxiliary. -/
theorem shift_gap {M z : Fin 6 → ℤ} {g : ℤ} {r : Fin 6 → ℚ}
    (hout : liftZ M ∉ A) (hs : Shifts A M r g z) : 3 * (g : ℚ) ≤ 20 * mass r := by
  obtain ⟨hg,hr,hz⟩ := hs
  have hg' : 0 ≤ (g : ℚ) := by exact_mod_cast hg.le
  obtain ⟨hr₁,hr₂⟩ := (mem_iff _).mp hr
  obtain ⟨hz₁,hz₂⟩ := (mem_iff _).mp hz
  rw [pair_sub, sub_eq_zero] at hr₁ hr₂
  rw [pair_sub, sub_eq_zero, pair_smul, pair_lift, pair_lift] at hz₁ hz₂
  have hn : ¬ (pairZ rowX z = 0 ∧ pairZ rowY z = 0) := by
    rintro ⟨hx,hy⟩
    apply hout
    rw [mem_iff, pair_lift, pair_lift, hz₁, hz₂, hx, hy]
    simp
  have low := mul_le_mul_of_nonneg_left (transformed_nonzero _ _ hn) hg'
  refine le_trans ?_ (transformed_bound r)
  rw [← hr₁, ← hr₂, pair_lift, pair_lift, hz₁, hz₂]
  rw [show 2 * (g * (pairZ rowX z : ℚ)) + g * (pairZ rowY z : ℚ) =
      g * (2 * (pairZ rowX z : ℚ) + pairZ rowY z) by ring,
    show -(g * (pairZ rowX z : ℚ)) + 2 * (g * (pairZ rowY z : ℚ)) =
      g * (-(pairZ rowX z : ℚ) + 2 * pairZ rowY z) by ring,
    abs_mul, abs_mul, abs_of_nonneg hg', ← mul_add, mul_comm (3 : ℚ)]
  exact low

theorem no_first_step {M z : Fin 6 → ℤ} {g : ℤ} {r : Fin 6 → ℚ}
    (hout : liftZ M ∉ A) (hs : Shifts A M r g z) : (g : ℚ) < 7 * mass r := by
  have hp : (0 : ℚ) < g := by exact_mod_cast hs.1
  linarith [shift_gap hout hs]

theorem strict_incompleteness :
    (∀ M, Near 7 A M) ∧ (∃ M, liftZ M ∉ A) ∧
    ∀ M r g z, Shifts A M r g z → 7 * mass r < g → liftZ M ∈ A := by
  refine ⟨near_seven, ⟨![1,0,0,0,0,0], ?_⟩, ?_⟩
  · norm_num [mem_iff, pair_lift, pairZ, rowX, rowY, Fin.sum_univ_succ]
  · intro M r g z hs ht
    by_contra hout
    exact (no_first_step hout hs).not_ge ht.le

end Nightfall.GLN.Price.IterationLimit
end

/-! ## Boundary -/

namespace Nightfall.GLN.Price.IterationLimit

/-- At the next integer height the two defining rows are themselves
admissible tests. Exactly the targets already in the span remain Near. -/
theorem near_eight_iff (M : Fin 6 → ℤ) : Near 8 A M ↔ liftZ M ∈ A := by
  constructor
  · intro h
    have hx : Height 8 rowX := by intro i; fin_cases i <;> norm_num [rowX]
    have hy : Height 8 rowY := by intro i; fin_cases i <;> norm_num [rowY]
    have hu := h rowX hx (fun x h' => ((mem_iff x).mp h').1)
    have hv := h rowY hy (fun x h' => ((mem_iff x).mp h').2)
    simp [mem_iff, hu, hv]
  · intro hm w _ hw
    have h := hw _ hm
    rw [pair_lift] at h
    exact_mod_cast h

end Nightfall.GLN.Price.IterationLimit

/-! ## ProductGap -/

/-! The obstruction holds for all finite sets of primes and all allowed shifts. -/
namespace Nightfall.GLN.Price.IterationLimit

theorem product_gap {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {M : Fin 6 → ℤ} (hout : liftZ M ∉ A) {v : ℚ} (hv : v ∈ Products 7 S A M) :
    21 / 20 ≤ v := by
  obtain ⟨r,g,z,hs,_,he⟩ := compress_product (by norm_num) hS hv
  refine le_trans ?_ he
  rw [le_div_iff₀ (by exact_mod_cast hs.1 : (0 : ℚ) < g)]
  linarith [shift_gap hout hs]

theorem no_product_step {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (M : Fin 6 → ℤ) :
    (∃ v ∈ Products 7 S A M, v < 1) ↔ liftZ M ∈ A := by
  constructor
  · rintro ⟨v,hv,h⟩
    by_contra hout
    linarith [product_gap hS hout hv]
  · intro h
    apply (product_iff_shift (by norm_num) hS).mpr
    refine ⟨0,1,M,⟨by decide,by simpa using h,by simp⟩,by simp,?_⟩
    simp [mass]

end Nightfall.GLN.Price.IterationLimit

/-! ## SharpGap -/

namespace Nightfall.GLN.Price.IterationLimit

/-- The uniform obstruction constant is sharp for every prime set, even the empty set. -/
theorem sharp_gap {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ M : Fin 6 → ℤ, liftZ M ∉ A ∧ Near 7 A M ∧
      IsLeast (Products 7 S A M) (21/20) := by
  let M : Fin 6 → ℤ := ![0,0,1,0,0,0]
  let r : Fin 6 → ℚ := ![1/10,-1/20,0,0,0,0]
  have hout : liftZ M ∉ A := by
    norm_num [mem_iff, pair_lift, pairZ, M, rowX, rowY, Fin.sum_univ_succ]
  have hs : Shifts A M r 1 M := by
    refine ⟨by decide,?_,by simp⟩
    rw [mem_iff, pair_sub, pair_sub, pair_lift, pair_lift]
    norm_num [pairZ, pair, M, r, rowX, rowY, Fin.sum_univ_succ]
  have hratio : 7 * mass r / ((1 : ℤ) : ℚ) = 21 / 20 := by
    norm_num [mass, r, Fin.sum_univ_succ]
  refine ⟨M,hout,near_seven M,?_,fun v hv => product_gap hS hout hv⟩
  rw [← hratio]
  exact product_of_shift 7 hS hs (by simp)

end Nightfall.GLN.Price.IterationLimit
