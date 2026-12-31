import Mathlib


open scoped BigOperators
namespace Nightfall.IntegralSpectral

theorem spectral_kernel_common {B L : Type*} [BooleanAlgebra B] [Lattice L]
    [OrderBot L] [IsModularLattice L] (part : B → L) (image : B → L)
    (himage : ∀ U, image U ≤ part U)
    (hdis : ∀ U, Disjoint (part Uᶜ) (part U))
    (tor : L) (hsplit : ∀ U, tor = image U ⊔ image Uᶜ) (U : B) :
    part U ⊓ tor = image U := by
  have hd : Disjoint (image Uᶜ) (part U) := (hdis U).mono_left (himage _)
  rw [hsplit U, inf_comm, sup_inf_assoc_of_le _ (himage U), hd.eq_bot, sup_bot_eq]

/-- Native kernel proof in homomorphism form. The split and disjointness
    conditions are consequences of the original spectral homomorphism fields. -/
theorem spectral_kernel_hom {B A L : Type*} [BooleanAlgebra B]
    [Lattice A] [BoundedOrder A] [Lattice L] [BoundedOrder L]
    [IsModularLattice L] (small : BoundedLatticeHom B A)
    (large : BoundedLatticeHom B L) (image : A → L)
    (image_sup : ∀ a b, image (a ⊔ b) = image a ⊔ image b)
    (compat : ∀ U, image (small U) ≤ large U) (U : B) :
    large U ⊓ image ⊤ = image (small U) := by
  apply spectral_kernel_common large (fun V => image (small V)) compat
  · intro V
    exact disjoint_compl_left.map large
  · intro V
    rw [← image_sup, ← map_sup, sup_compl_eq_top, map_top]

theorem restriction_antitone {L : Type*} [Preorder L] (r : ℕ → L → L)
    (rcomp : ∀ j k x, r k (r j x) = r (j+k) x)
    (contract : ∀ i x, r i x ≤ x) (x : L) : Antitone (fun i => r i x) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  change r (i+k) x ≤ r i x
  rw [← rcomp]
  exact contract k (r i x)


variable {B L : Type*} [Lattice B] [OrderTop B] [CompleteLattice L]

def prefixMeet (U : ℕ → B) : ℕ → B
| 0 => U 0
| k+1 => prefixMeet U k ⊓ U (k+1)

theorem prefix_le (U : ℕ → B) {i k : ℕ} (h : i ≤ k) :
    prefixMeet U k ≤ U i := by
  induction k with
  | zero => have : i = 0 := Nat.le_zero.mp h; subst i; rfl
  | succ k ih =>
    by_cases hi : i ≤ k
    · exact inf_le_left.trans (ih hi)
    · have : i = k+1 := by omega
      subst i
      exact inf_le_right

theorem prefix_antitone (U : ℕ → B) : Antitone (prefixMeet U) :=
  antitone_nat_of_succ_le fun k => inf_le_left

theorem prefix_fixed (U : ℕ → B) (h : Antitone U) (k : ℕ) :
    prefixMeet U k = U k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixMeet, ih, inf_eq_right.mpr (h (Nat.le_succ k))]

theorem le_part_prefix_iff (part : B → L) (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b)
    (U : ℕ → B) (k : ℕ) (x : L) :
    x ≤ part (prefixMeet U k) ↔ ∀ i ≤ k, x ≤ part (U i) := by
  induction k with
  | zero => simp [prefixMeet]
  | succ k ih =>
    rw [prefixMeet, hpart, le_inf_iff, ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      by_cases h' : i ≤ k
      · exact h i h'
      · have : i = k+1 := by omega
        subst i
        exact hk
    · intro h
      exact ⟨fun i hi => h i (hi.trans (Nat.le_succ k)), h _ le_rfl⟩

def staircase (part : B → L) (pre : ℕ → L → L) (U : ℕ → B) : L :=
  ⨅ i, pre i (part (U i))

theorem le_staircase_iff (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i)) (U : ℕ → B) (x : L) :
    x ≤ staircase part pre U ↔ ∀ i, r i x ≤ part (U i) := by
  simp only [staircase, le_iInf_iff]
  exact forall_congr' fun i => (gc i x (part (U i))).symm

theorem staircase_prefix (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b)
    (ha : ∀ x, Antitone (fun i => r i x)) (U : ℕ → B) :
    staircase part pre U = staircase part pre (prefixMeet U) := by
  apply le_antisymm
  · apply (le_staircase_iff part r pre gc _ _).mpr
    intro k
    apply (le_part_prefix_iff part hpart U k _).mpr
    intro i hi
    exact (ha _ hi).trans ((le_staircase_iff part r pre gc U _).mp le_rfl i)
  · apply (le_staircase_iff part r pre gc _ _).mpr
    intro k
    exact (le_part_prefix_iff part hpart U k _).mp
      ((le_staircase_iff part r pre gc _ _).mp le_rfl k) k le_rfl



/-- All truncations transport exactly, not just the full-depth case j+k=n.
    This is the common ABC/GLN torsion-transport theorem. -/
theorem spectral_torsion_transport (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (ha : ∀ x, Antitone (fun i => r i x))
    (rzero : ∀ x, r 0 x = x)
    (rcomp : ∀ j k x, r k (r j x) = r (j+k) x)
    (val : L → ℝ) (mass : B → ℝ) (n : ℕ)
    (strict : ∀ {x y}, x ≤ y → val y ≤ val x → x = y)
    (ranknull : ∀ j x, val x = val (x ⊓ pre j ⊥) + val (r j x))
    (vmass : ∀ k ≤ n, ∀ U, val (part U ⊓ pre k ⊥) = (k : ℝ)*mass U)
    (j k : ℕ) (hjk : j+k ≤ n) (U : B) :
    r j (part U ⊓ pre (j+k) ⊥) = part U ⊓ pre k ⊥ := by
  let E := part U ⊓ pre (j+k) ⊥
  have hkill : r (j+k) E ≤ ⊥ := (gc _ _ _).mpr inf_le_right
  have hcontract : r j E ≤ E := (ha E (Nat.zero_le j)).trans_eq (rzero E)
  have ht : pre j ⊥ ≤ pre (j+k) ⊥ := by
    apply (gc _ _ _).mp
    exact (ha _ (Nat.le_add_right j k)).trans ((gc j _ _).mpr le_rfl)
  have hi : E ⊓ pre j ⊥ = part U ⊓ pre j ⊥ := by
    dsimp [E]
    rw [inf_assoc, inf_eq_right.mpr ht]
  have hle : r j E ≤ part U ⊓ pre k ⊥ := by
    refine le_inf (hcontract.trans inf_le_left) ((gc k _ _).mp ?_)
    rw [rcomp]
    exact hkill
  apply strict hle
  have h := ranknull j E
  rw [hi, vmass j (by omega) U] at h
  have hE : val E = ((j+k : ℕ) : ℝ) * mass U := vmass _ hjk _
  rw [hE, Nat.cast_add] at h
  rw [vmass k (by omega) U]
  linarith

/-- The common rank-nullity staircase argument, independent of the Gaussian
    presentation and of the logarithmic measure coordinate. -/
theorem val_staircase_nested (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hpart : Monotone part)
    (ha : ∀ x, Antitone (fun i => r i x))
    (rzero : ∀ x, r 0 x = x)
    (rstep : ∀ i x, r 1 (r i x) = r (i+1) x)
    (n : ℕ) (rn : ∀ x, r n x = ⊥)
    (tor : ℕ → L) (kill : ∀ i U, r i (part U ⊓ tor i) = ⊥)
    (shift : ∀ k < n, ∀ U, r k (part U ⊓ tor (k+1)) = part U ⊓ tor 1)
    (val : L → ℝ) (mass : B → ℝ)
    (vzero : val ⊥ = 0)
    (ranknull : ∀ x, val x = val (x ⊓ tor 1) + val (r 1 x))
    (vmass : 0 < n → ∀ U, val (part U ⊓ tor 1) = mass U)
    (U : ℕ → B) (anti : Antitone U) :
    val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (U i) := by
  let D := staircase part pre U
  let v (k : ℕ) := val (r k D)
  have step (k : ℕ) (hk : k < n) : v k - v (k+1) = mass (U k) := by
    let E := part (U k) ⊓ tor (k+1)
    have hE : E ≤ D := by
      apply (le_staircase_iff part r pre gc U E).mpr
      intro i
      by_cases hi : i ≤ k
      · exact ((ha E (Nat.zero_le i)).trans_eq (rzero E)).trans
          (inf_le_left.trans (hpart (anti hi)))
      · have hki : k+1 ≤ i := by omega
        exact (ha E hki).trans (by dsimp [E]; rw [kill]; exact bot_le)
    have lower : part (U k) ⊓ tor 1 ≤ r k D := by
      rw [← shift k hk]
      exact (gc k).monotone_l hE
    have upper : r k D ≤ part (U k) :=
      (le_staircase_iff part r pre gc U D).mp le_rfl k
    have eq : r k D ⊓ tor 1 = part (U k) ⊓ tor 1 :=
      (inf_le_inf_right _ upper).antisymm (le_inf lower inf_le_right)
    have h := ranknull (r k D)
    rw [eq, vmass (by omega : 0 < n), rstep] at h
    dsimp [v]
    linarith
  have h0 : v 0 = val D := by simp [v, rzero]
  have hn : v n = 0 := by simp [v, rn, vzero]
  calc
    val D = v 0 - v n := by rw [h0,hn,sub_zero]
    _ = ∑ k ∈ Finset.range n, (v k - v (k+1)) := (Finset.sum_range_sub' v n).symm
    _ = _ := Finset.sum_congr rfl fun k hk => step k (Finset.mem_range.mp hk)

/-- General, nonnested spectral windows: the exact loss is the sum of
    the masses discarded by the prefixMeet-intersection operation. -/
theorem val_staircase_arbitrary (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b)
    (ha : ∀ x, Antitone (fun i => r i x))
    (val : L → ℝ) (mass : B → ℝ) (n : ℕ)
    (nested : ∀ U : ℕ → B, Antitone U →
      val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (U i)) (U : ℕ → B) :
    val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (prefixMeet U i) := by
  rw [staircase_prefix part r pre gc hpart ha U]
  exact nested _ (prefix_antitone U)

theorem val_staircase_deficit (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b)
    (ha : ∀ x, Antitone (fun i => r i x))
    (val : L → ℝ) (mass : B → ℝ) (n : ℕ)
    (nested : ∀ U : ℕ → B, Antitone U →
      val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (U i)) (U : ℕ → B) :
    (∑ i ∈ Finset.range n, mass (U i)) - val (staircase part pre U) =
      ∑ i ∈ Finset.range n, (mass (U i) - mass (prefixMeet U i)) := by
  rw [val_staircase_arbitrary part r pre gc hpart ha val mass n nested U, Finset.sum_sub_distrib]

/-- Complete common valuation theorem, with no antitone assumption on the
    original windows and no assumed staircase valuation or torsion transport.
    Only the native primitive rank/nullity, part valuation and adjunction laws
    are used. -/
theorem spectral_valuation_complete (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hm : Monotone part)
    (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b)
    (ha : ∀ x, Antitone (fun i => r i x))
    (rzero : ∀ x, r 0 x = x)
    (rcomp : ∀ j k x, r k (r j x) = r (j+k) x)
    (val : L → ℝ) (mass : B → ℝ) (n : ℕ)
    (rn : ∀ x, r n x = ⊥)
    (strict : ∀ {x y}, x ≤ y → val y ≤ val x → x = y)
    (ranknull : ∀ j x, val x = val (x ⊓ pre j ⊥) + val (r j x))
    (vmass : ∀ k ≤ n, ∀ U, val (part U ⊓ pre k ⊥) = (k : ℝ)*mass U)
    (vzero : val ⊥ = 0) (U : ℕ → B) :
    val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (prefixMeet U i) := by
  apply val_staircase_arbitrary part r pre gc hpart ha val mass n _ U
  intro V anti
  apply val_staircase_nested part r pre gc hm ha rzero (fun i x => rcomp i 1 x) n rn
      (fun j => pre j ⊥) _ _ val mass vzero (ranknull 1) _ V anti
  · intro i W
    exact le_bot_iff.mp ((gc i _ _).mpr inf_le_right)
  · intro k hk W
    exact spectral_torsion_transport part r pre gc ha rzero rcomp val mass n strict
      ranknull vmass k 1 (by omega) W
  · intro hn W
    simpa using vmass 1 (by omega) W


theorem staircase_mono (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i)) (hm : Monotone part)
    {U V : ℕ → B} (h : ∀ i, U i ≤ V i) :
    staircase part pre U ≤ staircase part pre V := by
  apply (le_staircase_iff part r pre gc _ _).mpr
  intro i
  exact ((le_staircase_iff part r pre gc U _).mp le_rfl i).trans (hm (h i))

theorem staircase_inf (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b) (U V : ℕ → B) :
    staircase part pre (fun i => U i ⊓ V i) =
      staircase part pre U ⊓ staircase part pre V := by
  apply eq_of_forall_le_iff fun x => ?_
  simp only [le_staircase_iff part r pre gc, hpart, le_inf_iff, forall_and]

/-- In the strictly valued modular model, nested spectral windows actually
    preserve joins, not merely intersections. -/
theorem staircase_sup_nested (part : B → L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (hm : Monotone part)
    (hpart : ∀ a b, part (a ⊓ b) = part a ⊓ part b)
    (val : L → ℝ) (mass : B → ℝ) (n : ℕ)
    (strict : ∀ {x y}, x ≤ y → val y ≤ val x → x = y)
    (modular : ∀ x y, val (x ⊔ y) + val (x ⊓ y) = val x + val y)
    (massmod : ∀ x y, mass (x ⊔ y) + mass (x ⊓ y) = mass x + mass y)
    (nested : ∀ U : ℕ → B, Antitone U →
       val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (U i))
    (U V : ℕ → B) (hU : Antitone U) (hV : Antitone V) :
    staircase part pre U ⊔ staircase part pre V =
      staircase part pre (fun i => U i ⊔ V i) := by
  apply strict
  · exact sup_le
      (staircase_mono part r pre gc hm fun i => le_sup_left)
      (staircase_mono part r pre gc hm fun i => le_sup_right)
  · have h := modular (staircase part pre U) (staircase part pre V)
    rw [← staircase_inf part r pre gc hpart] at h
    have hI : Antitone (fun i => U i ⊓ V i) := fun i j hij => inf_le_inf (hU hij) (hV hij)
    have hS : Antitone (fun i => U i ⊔ V i) := fun i j hij => sup_le_sup (hU hij) (hV hij)
    rw [nested _ hI, nested _ hU, nested _ hV] at h
    rw [nested _ hS]
    have hsum : (∑ i ∈ Finset.range n, mass (U i ⊔ V i)) +
        (∑ i ∈ Finset.range n, mass (U i ⊓ V i)) =
        (∑ i ∈ Finset.range n, mass (U i)) +
        (∑ i ∈ Finset.range n, mass (V i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => massmod _ _
    linarith

/-- The excess nominal mass vanishes exactly when each prefix closure
    removes zero mass. -/
theorem prefix_deficit_zero_iff (mass : B → ℝ) (hm : Monotone mass)
    (U : ℕ → B) (n : ℕ) :
    (∑ i ∈ Finset.range n, (mass (U i) - mass (prefixMeet U i))) = 0 ↔
      ∀ i < n, mass (U i) = mass (prefixMeet U i) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hm (prefix_le U le_rfl)))]
  simp [Finset.mem_range, sub_eq_zero]


end Nightfall.IntegralSpectral
