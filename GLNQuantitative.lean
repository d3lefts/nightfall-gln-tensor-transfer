module

public import GLNComplete
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Dimension-only bounds for GLN rounding depth
NIGHTFALL Research · 30 December 2026 · v4.0 -/

/-! ## Depth -/
/-! Quantitative composition, face lifting and simultaneous layer removal.
Depth counts nested integer divisions. All other rules preserve depth. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι : Type} {S T : Rules ι} {a f : ι → ℤ} {u b c : ℤ} {n k m : ℕ}

def stage (S : Rules ι) (k : ℕ) : Rules ι := DerAt S k

/-- The original inequalities together with both signs of an equation. -/
def face (S : Rules ι) (a : ι → ℤ) (u : ℤ) : Rules ι :=
  extra (extra S a u) (-a) (-u)

theorem DerAt.mono (h : DerAt S n f b) (hn : n ≤ k) : DerAt S k f b := by
  induction h generalizing k with
  | hyp h => exact .hyp h
  | zero => exact .zero
  | add _ _ hi hj => exact .add (hi hn) (hj hn)
  | scale d hd _ hi => exact .scale d hd (hi hn)
  | weak _ h hi => exact .weak (hi hn) h
  | cut d hd _ hc hi =>
    cases k with
    | zero => omega
    | succ k => exact .cut d hd (hi (by omega)) hc

theorem DerAt.bind (h : DerAt T n f b) (hT : ∀ g c, T g c → DerAt S k g c) :
    DerAt S (k+n) f b := by
  induction h with
  | hyp h => exact (hT _ _ h).mono (by omega)
  | zero => exact .zero
  | add _ _ hi hj => exact .add hi hj
  | scale d hd _ hi => exact .scale d hd hi
  | weak _ h hi => exact .weak hi h
  | cut d hd _ hc hi => exact .cut d hd hi hc

theorem DerAt.of_stage (h : DerAt (stage S k) n f b) : DerAt S (k+n) f b :=
  h.bind fun _ _ hg => hg

theorem DerAt.to_stage (h : DerAt S m f b) (hm : m ≤ k+n) :
    DerAt (stage S k) n f b := by
  induction h generalizing n with
  | hyp h => exact .hyp (DerAt.hyp h)
  | zero => exact .zero
  | add _ _ hi hj => exact .add (hi hm) (hj hm)
  | scale d hd _ hi => exact .scale d hd (hi hm)
  | weak _ h hi => exact .weak (hi hm) h
  | cut d hd h hc hi =>
    cases n with
    | zero => exact .hyp ((DerAt.cut d hd h hc).mono (by omega))
    | succ n => exact .cut d hd (hi (by omega)) hc

theorem stage_iff : DerAt (stage S k) n f b ↔ DerAt S (k+n) f b :=
  ⟨.of_stage, fun h => h.to_stage le_rfl⟩

/-- A proof under a tight face assumption lifts to a proof of a shifted
inequality at the same depth after the original bound becomes available. -/
theorem DerAt.lift_face (ha : DerAt S k a u)
    (h : DerAt (extra S (-a) (-u)) n f b) :
    ∃ t : ℤ, 0 ≤ t ∧ DerAt S (k+n) (f + t • a) (b + t*u) := by
  induction h with
  | @hyp n f b h =>
    rcases h with hs | ⟨rfl,rfl⟩
    · exact ⟨0,le_rfl,by simpa using DerAt.hyp (n := k+n) hs⟩
    · exact ⟨1,by decide,by simpa using DerAt.zero (S := S) (n := k+n)⟩
  | @zero n => exact ⟨0,le_rfl,by simpa using DerAt.zero (S := S) (n := k+n)⟩
  | @add n f g b c _ _ ih jh =>
    obtain ⟨t,ht,hi⟩ := ih
    obtain ⟨s,hs,hj⟩ := jh
    refine ⟨t+s,add_nonneg ht hs,?_⟩
    rw [add_smul,add_mul,add_add_add_comm f g,add_add_add_comm b c]
    exact .add hi hj
  | @scale n f b d hd _ ih =>
    obtain ⟨t,ht,hi⟩ := ih
    refine ⟨d*t,mul_nonneg hd ht,?_⟩
    rw [mul_smul,← smul_add,mul_assoc,← mul_add]
    exact .scale d hd hi
  | weak _ hbc ih =>
    obtain ⟨t,ht,hi⟩ := ih
    exact ⟨t,ht,.weak hi (add_le_add_left hbc _)⟩
  | @cut n f b c d hd _ hbc ih =>
    obtain ⟨t,ht,hi⟩ := ih
    refine ⟨t,ht,?_⟩
    have hd' : 0 ≤ (d-1)*t := mul_nonneg (by omega) ht
    have hk := hi.add ((ha.mono (Nat.le_add_right k n)).scale _ hd')
    have he : d • f + t • a + ((d-1)*t) • a = d • (f + t • a) := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he] at hk
    exact .cut d hd hk (by linarith)

/-- Refute the top face in n rounds and lower its bound in one more. -/
theorem DerAt.lower_face (ha : DerAt S k a u)
    (he : DerAt (extra S (-a) (-u)) n 0 (-1)) : DerAt S (k+n+1) a (u-1) := by
  obtain ⟨t,ht,hh⟩ := ha.lift_face he
  have hk := hh.add (ha.mono (Nat.le_add_right k n))
  have h : t • a + a = (t + 1) • a := by rw [add_smul,one_smul]
  rw [zero_add,h] at hk
  exact .cut (t+1) (by omega) hk (by ring_nf; omega)

/-- The restricted proof can use both signs of the equation without paying
again for the upper bound. -/
theorem DerAt.lower_level (ha : DerAt S k a u)
    (he : DerAt (face S a u) n 0 (-1)) : DerAt S (k+n+1) a (u-1) := by
  have ha' : DerAt (stage S k) 0 a u := .hyp ha
  have he' : DerAt (extra (stage S k) (-a) (-u)) n 0 (-1) := by
    apply he.substitute
    rintro m f b ((hs | ⟨rfl,rfl⟩) | hf)
    · exact .hyp (.inl (.hyp hs))
    · exact .hyp (.inl ha)
    · exact .hyp (.inr hf)
  have ht := ha'.lower_face he'
  rw [Nat.zero_add] at ht
  exact ht.of_stage

/-- The number of successive top layers removed is bounded by m. -/
theorem DerAt.tighten_le (ha : DerAt S k f b)
    (he : ∀ u : ℤ, c < u → u ≤ b → DerAt (face S f u) n 0 (-1))
    (hg : (b-c).toNat ≤ m) : DerAt S (k+m*(n+1)) f c := by
  induction m generalizing k b with
  | zero => exact (ha.weak (by omega)).mono (by omega)
  | succ m ih =>
    by_cases h : b ≤ c
    · exact (ha.weak h).mono (by omega)
    have h' := ha.lower_level (he b (by omega) le_rfl)
    have hh := ih h' (fun u hu hle => he u hu (by omega)) (by omega)
    rw [Nat.succ_mul]
    exact hh.mono (by omega)

/-- Integer objective tightening with one face-refutation budget per layer. -/
theorem DerAt.tighten (ha : DerAt S k f b)
    (he : ∀ u : ℤ, c < u → u ≤ b → DerAt (face S f u) n 0 (-1)) :
    DerAt S (k+(b-c).toNat*(n+1)) f c := ha.tighten_le he le_rfl


/-- Reversing both signs preserves the defining face. -/
theorem face_neg (S : Rules ι) (f : ι → ℤ) (u : ℤ) :
    face S (-f) (-u) = face S f u := by
  funext g b
  simp only [face,extra,neg_neg]
  exact propext (or_right_comm)

/-- Strip the integer levels from opposite ends concurrently. For L levels
the budget is ceil(L/2) face refutations and the same number of final cuts. -/
theorem DerAt.refute_interval {v : ℤ} (hp : DerAt S k f b) (hn : DerAt S k (-f) (-v))
    (he : ∀ u : ℤ, v ≤ u → u ≤ b → DerAt (face S f u) n 0 (-1)) :
    DerAt S (k + (b-v+2).toNat / 2 * (n+1)) 0 (-1) := by
  let t : ℤ := (v+b)/2
  have hp' := hp.tighten_le (c := t) (m := (b-v+2).toNat / 2)
    (fun u hu hv => he u (by unfold t at *; omega) hv)
    (by unfold t; omega)
  have hn' := hn.tighten_le (c := -(t+1)) (m := (b-v+2).toNat / 2) (n := n)
    (fun u hu hv => by
      rw [show u = -(-u) by omega,face_neg]
      exact he _ (by omega) (by unfold t at *; omega))
    (by unfold t; omega)
  have hs := hp'.add hn'
  rw [add_neg_cancel,show t + -(t+1) = -1 by omega] at hs
  exact hs

/-- Refutation budget from integer level widths in each remaining dimension.
At dimension zero one round permits exclusion of a fractional singleton. -/
def flatDepth (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + ((W (d+1) + 2)/2) * (flatDepth W d + 1)

/-- A certificate of a recursive width bound. Each internal node records
a pair of rounded bounds and certificates for all the intervening levels.
The supplied level bounds have to be derivations in the actual input rules. -/
inductive WidthTree (W : ℕ → ℕ) : ℕ → Rules ι → Prop
  | leaf {d S} : DerAt S 1 0 (-1) → WidthTree W d S
  | node {d S f v b} : DerAt S 1 f b → DerAt S 1 (-f) (-v) →
      (b-v).toNat ≤ W (d+1) →
      (∀ u : ℤ, v ≤ u → u ≤ b → WidthTree W d (face S f u)) →
      WidthTree W (d+1) S

variable {W : ℕ → ℕ} {d w : ℕ}

theorem flatDepth_one_le (W : ℕ → ℕ) (d : ℕ) : 1 ≤ flatDepth W d := by
  cases d <;> simp only [flatDepth] <;> omega

theorem WidthTree.refute (h : WidthTree W d S) : DerAt S (flatDepth W d) 0 (-1) := by
  induction h with
  | leaf h => exact h.mono (flatDepth_one_le _ _)
  | @node d T f v b hp hn hw _ ih =>
    apply (hp.refute_interval hn ih).mono
    rw [flatDepth]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem flatDepth_le (hw : ∀ i, 1 ≤ i → i ≤ d → W i ≤ w) :
    flatDepth W d + 1 ≤ 2 * ((w+2)/2 + 1)^d := by
  induction d with
  | zero => simp [flatDepth]
  | succ d ih =>
    have prev := ih (fun i hi hi' => hw i hi (by omega))
    have cap := hw (d+1) (by omega) le_rfl
    have hle : (W (d+1)+2)/2 ≤ (w+2)/2 := by omega
    have hpos := flatDepth_one_le W d
    rw [flatDepth,pow_succ,← Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ prev)
    have hmul := Nat.mul_le_mul_right (flatDepth W d + 1) hle
    rw [Nat.mul_comm (flatDepth W d + 1), Nat.add_mul, Nat.one_mul]
    omega

end Nightfall.GLN.Price.Cuts

/-! ## BoxDepth -/
/-! Elementary width certificates for integer boxes. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι : Type} {S : Rules ι} {k : ℕ} {lo hi : ι → ℤ} {w : ℕ}

/-- For linear width 2d−1 the exact splitting factor in dimension d is d. -/
theorem flatDepth_factorial_aux {W : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hw : ∀ i, 1 ≤ i → i ≤ d → W i ≤ 2*i - 1) :
    flatDepth W d + 1 + 2 ≤ 6 * Nat.factorial d := by
  induction d with
  | zero => omega
  | succ n ih =>
    have hw' := hw (n+1) (by omega) le_rfl
    have hcap : (W (n+1) + 2)/2 ≤ n+1 := by omega
    rw [flatDepth,Nat.factorial_succ]
    by_cases hn : n = 0
    · subst n
      simp only [flatDepth,Nat.factorial_zero]
      omega
    have hi := ih (by omega) (fun i hi hi' => hw i hi (by omega))
    have hm := Nat.mul_le_mul hcap (le_refl (flatDepth W n + 1))
    have hr := Nat.mul_le_mul_left (n+1) hi
    rw [Nat.mul_add (n+1) (flatDepth W n + 1),Nat.mul_left_comm (n+1) 6] at hr
    omega

theorem flatDepth_factorial {W : ℕ → ℕ} {d : ℕ}
    (hw : ∀ i, 1 ≤ i → i ≤ d → W i ≤ 2*i - 1) :
    flatDepth W d + 1 ≤ 6 * Nat.factorial d := by
  by_cases hd : d = 0
  · subst d; simp [flatDepth]
  have h := flatDepth_factorial_aux (by omega) hw
  omega

/-- Two-sided integral coordinate bounds available after k rounds. -/
def BoxAt [DecidableEq ι] (S : Rules ι) (k : ℕ) (lo hi : ι → ℤ) : Prop :=
  ∀ i, DerAt S k (unitV i) (hi i) ∧ DerAt S k (-unitV i) (-lo i)

theorem DerAt.sum {α : Type} (s : Finset α) (f : α → ι → ℤ) (b : α → ℤ)
    (h : ∀ i, DerAt S k (f i) (b i)) :
    DerAt S k (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (DerAt.zero (S := S) (n := k))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h i) ih

theorem DerAt.on_face {g : ι → ℤ} {b : ℤ} (h : DerAt S k g b) (f : ι → ℤ) (u : ℤ) :
    DerAt (face S f u) k g b := h.substitute fun _ _ _ h' => .hyp (.inl (.inl h'))

variable [DecidableEq ι] [Fintype ι]

theorem BoxAt.singleton_cap (h : BoxAt S k lo lo) (v : ι → ℤ) :
    DerAt S k v (pairZ lo v) := by
  have he (i) : DerAt S k (v i • unitV i) (lo i * v i) := by
    rw [mul_comm]
    by_cases hi : 0 ≤ v i
    · exact .scale _ hi (h i).1
    · simpa using DerAt.scale (-v i) (by omega) (h i).2
  simpa only [expand_units,pairZ] using DerAt.sum Finset.univ _ _ he

theorem BoxAt.singleton_empty (h : BoxAt S k lo lo) (hem : ∀ l, ¬ Valid S l) :
    DerAt S k 0 (-1) := by
  have hh := hem lo
  unfold Valid at hh
  push Not at hh
  obtain ⟨f,b,hs,hb⟩ := hh
  have hd := DerAt.add (DerAt.hyp hs) (h.singleton_cap (-f))
  rw [add_neg_cancel,dot_neg] at hd
  exact hd.weak (by omega)

/-- Split only the coordinates which have not been fixed. No simultaneous
geometric separation theorem is required for this height-dependent bound. -/
theorem widthTree_box_aux (s : Finset ι) (h : BoxAt S 1 lo hi)
    (hw : ∀ i ∈ s, (hi i - lo i).toNat ≤ w) (hfix : ∀ i ∉ s, lo i = hi i)
    (hem : ∀ l, ¬ Valid S l) : WidthTree (fun _ => w) s.card S := by
  induction s using Finset.induction_on generalizing S lo hi with
  | empty =>
    have he : lo = hi := funext (fun i => hfix i (by simp))
    subst hi
    exact .leaf (h.singleton_empty hem)
  | @insert i s hnot ih =>
    rw [Finset.card_insert_of_notMem hnot]
    refine .node (h i).1 (h i).2 (hw i (Finset.mem_insert_self _ _)) ?_
    intro u _ _
    apply ih (lo := Function.update lo i u) (hi := Function.update hi i u)
    · intro j
      by_cases he : j = i
      · subst j
        rw [Function.update_self,Function.update_self]
        exact ⟨.hyp (.inl (.inr ⟨rfl,rfl⟩)),.hyp (.inr ⟨rfl,rfl⟩)⟩
      · rw [Function.update_of_ne he,Function.update_of_ne he]
        exact ⟨(h j).1.on_face _ _,(h j).2.on_face _ _⟩
    · intro j hj
      have he : j ≠ i := fun e => hnot (e ▸ hj)
      rw [Function.update_of_ne he,Function.update_of_ne he]
      exact hw j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases he : j = i
      · subst j; simp
      rw [Function.update_of_ne he,Function.update_of_ne he]
      exact hfix j (by simp [he,hj])
    · exact fun l hl => hem l (fun g b hb => hl g b (Or.inl (Or.inl hb)))

theorem widthTree_box (h : BoxAt S 1 lo hi)
    (hw : ∀ i, (hi i - lo i).toNat ≤ w) (hem : ∀ l, ¬ Valid S l) :
    WidthTree (fun _ => w) (Fintype.card ι) S :=
  widthTree_box_aux Finset.univ h (fun i _ => hw i) (by simp) hem

theorem BoxAt.tighten {f : ι → ℤ} {b c : ℤ} (h : BoxAt S 1 lo hi)
    (hw : ∀ i, (hi i - lo i).toNat ≤ w)
    (ha : DerAt S k f b) (hv : ∀ l, Valid S l → pairZ l f ≤ c) :
    DerAt S (k+(b-c).toNat*(flatDepth (fun _ => w) (Fintype.card ι)+1)) f c := by
  apply ha.tighten
  intro u hu _
  apply WidthTree.refute
  apply widthTree_box (lo := lo) (hi := hi) _ hw
  · intro l hl
    have hp := hv l (fun g v hg => hl _ _ (Or.inl (Or.inl hg)))
    have hn := hl (-f) (-u) (Or.inr ⟨rfl,rfl⟩)
    rw [dot_neg] at hn
    omega
  · exact fun i => ⟨(h i).1.on_face _ _,(h i).2.on_face _ _⟩

variable {κ γ : Type} [LinearOrder γ] {F : κ → ι → ℤ}
  {c : κ → γ} {C : γ} {B : ℤ} {M : ι → ℤ}

omit [Fintype ι] in
theorem signed_box_at : BoxAt (premises B F c C) k (fun _ => -B) (fun _ => B) := by
  intro i
  rw [neg_neg]
  exact ⟨.hyp (.inl ⟨rfl,i,.inl rfl⟩),.hyp (.inl ⟨rfl,i,.inr rfl⟩)⟩

theorem signed_cap_at (M : ι → ℤ) :
    DerAt (premises B F c C) 0 M (B * ∑ i, |M i|) := by
  have he (i) : DerAt (premises B F c C) 0 (M i • unitV i) (B * |M i|) := by
    rw [mul_comm]
    by_cases hm : 0 ≤ M i
    · rw [abs_of_nonneg hm]
      exact .scale _ hm (.hyp (.inl ⟨rfl,i,.inl rfl⟩))
    · rw [abs_of_neg (by omega : M i < 0)]
      have hn : DerAt (premises B F c C) 0 (-unitV i) B := .hyp (.inl ⟨rfl,i,.inr rfl⟩)
      simpa using hn.scale (-M i) (by omega)
  rw [Finset.mul_sum]
  simpa only [expand_units] using DerAt.sum Finset.univ _ _ he

theorem boxed_depth (h : Near (B : ℚ) (Pool F c C) M) :
    DerAt (premises B F c C)
      ((B * ∑ i, |M i|).toNat * (flatDepth (fun _ => 2 * B.toNat) (Fintype.card ι)+1))
      M 0 := by
  have hv : ∀ l, Valid (premises B F c C) l → pairZ l M ≤ 0 := by
    intro l hl
    obtain ⟨hh,ha⟩ := valid_iff.mp hl
    exact (h l hh ha).le
  simpa only [zero_add,sub_zero] using signed_box_at.tighten
    (w := 2 * B.toNat) (fun _ => by omega) (signed_cap_at M) hv

end Nightfall.GLN.Price.Cuts

/-! ## RealSet -/
namespace Nightfall.GLN.Price.Cuts

def realFeasible {ι : Type} [Fintype ι] (S : Rules ι) : Set (ι → ℝ) :=
  {x | ∀ f b, S f b → evalK f x ≤ (b : ℝ)}

end Nightfall.GLN.Price.Cuts

/-! ## Farkas -/
/-! Integer certificates for valid real cuts via coordinate elimination.
Derivable lower and upper bounds on each coordinate suffice. The rule set
may be infinite. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι : Type} [Fintype ι] {S : Rules ι}

private theorem eval_lin (a b : ℤ) (f g : ι → ℤ) (x : ι → ℝ) :
    evalK (a • f + b • g) x = (a : ℝ) * evalK f x + (b : ℝ) * evalK g x := by
  simp only [evalK,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,
    add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

private def supported (s : Finset ι) (f : ι → ℤ) := ∀ i ∉ s, f i = 0

private def partialSol (S : Rules ι) (s : Finset ι) (x : ι → ℝ) :=
  ∀ (f : ι → ℤ) (b : ℤ), DerAt S 0 f b → supported s f → evalK f x ≤ (b : ℝ)

variable [DecidableEq ι] {lo hi : ι → ℤ}

private theorem eval_bump (x : ι → ℝ) (i : ι) (t : ℝ) (f : ι → ℤ) :
    evalK f (fun j => x j + if i = j then t else 0) = evalK f x + (f i : ℝ) * t := by
  simp [evalK,mul_add,Finset.sum_add_distrib]

private theorem cross_le {s : Finset ι} {x : ι → ℝ} {i : ι}
    (hx : partialSol S s x) {f g : ι → ℤ} {b c : ℤ}
    (hf : DerAt S 0 f b) (hfs : supported (insert i s) f) (hfi : f i < 0)
    (hg : DerAt S 0 g c) (hgs : supported (insert i s) g) (hgi : 0 < g i) :
    ((b : ℝ) - evalK f x) / (f i : ℝ) ≤ ((c : ℝ) - evalK g x) / (g i : ℝ) := by
  have hs : supported s (g i • f + (-f i) • g) := by
    intro j hj
    by_cases he : j = i
    · subst j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · have hn : j ∉ insert i s := by simp [he,hj]
      simp [hfs j hn,hgs j hn]
  have h := hx _ _ ((hf.scale (g i) hgi.le).add (hg.scale (-f i) (by omega))) hs
  rw [eval_lin] at h
  push_cast at h
  rw [le_div_iff₀ (by exact_mod_cast hgi : 0 < (g i : ℝ)),div_mul_eq_mul_div,
    div_le_iff_of_neg (by exact_mod_cast hfi : (f i : ℝ) < 0)]
  linarith

private theorem extend_partial (hb : BoxAt S 0 lo hi) {s : Finset ι}
    {x : ι → ℝ} (hx : partialSol S s x) (i : ι) :
    ∃ y, partialSol S (insert i s) y := by
  let L : Set ℝ := {t | ∃ f b, DerAt S 0 f b ∧ supported (insert i s) f ∧ f i < 0 ∧
    t = ((b : ℝ) - evalK f x) / (f i : ℝ)}
  have hu : supported (insert i s) (unitV i) := by
    intro j hj
    simp [unitV,show i ≠ j by intro h; subst i; simp at hj]
  have hn : L.Nonempty := by
    have hv : supported (insert i s) (-unitV i) := fun j hj => by simp [hu j hj]
    exact ⟨_,_,_,(hb i).2,hv,by simp [unitV],rfl⟩
  have hupper {g : ι → ℤ} {c : ℤ} (hg : DerAt S 0 g c)
      (hgs : supported (insert i s) g) (hgi : 0 < g i) :
      ∀ t ∈ L, t ≤ ((c : ℝ) - evalK g x) / (g i : ℝ) := by
    rintro _ ⟨f,b,hf,hfs,hfi,rfl⟩
    exact cross_le hx hf hfs hfi hg hgs hgi
  have hbd : BddAbove L := ⟨_,fun {_} h => hupper (hb i).1 hu (by simp [unitV]) _ h⟩
  refine ⟨fun j => x j + if i = j then sSup L else 0,?_⟩
  intro f b hf hs
  rw [eval_bump]
  rcases lt_trichotomy (f i) 0 with hl|hz|hr
  · have h := le_csSup hbd (show ((b : ℝ) - evalK f x) / (f i : ℝ) ∈ L from
      ⟨f,b,hf,hs,hl,rfl⟩)
    rw [div_le_iff_of_neg (by exact_mod_cast hl : (f i : ℝ) < 0)] at h
    linarith
  · have he : supported s f := by
      intro j hj
      by_cases h : j = i
      · exact h.symm ▸ hz
      · exact hs j (by simp [h,hj])
    simpa [hz] using hx _ _ hf he
  · have h := csSup_le hn (hupper hf hs hr)
    rw [le_div_iff₀ (by exact_mod_cast hr : 0 < (f i : ℝ))] at h
    linarith

theorem real_refute (hb : BoxAt S 0 lo hi) (h : ∀ x, x ∉ realFeasible S) :
    DerAt S 0 0 (-1) := by
  by_contra hn
  have H (s : Finset ι) : ∃ x, partialSol S s x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,?_⟩
      intro f b hf he
      have hz : f = 0 := funext fun i => he _ (by simp)
      subst f
      have hnn : 0 ≤ b := by
        by_contra! ht
        exact hn (hf.weak (by omega))
      simpa [evalK] using hnn
    | @insert i s _ ih =>
      obtain ⟨x,hx⟩ := ih
      exact extend_partial hb hx i
  obtain ⟨x,hx⟩ := H Finset.univ
  exact h x (fun f b hf => hx _ _ (.hyp hf) (by simp [supported]))

omit [Fintype ι] [DecidableEq ι] in
private theorem discharge_linear {a f : ι → ℤ} {u b : ℤ} {n : ℕ}
    (h : DerAt (extra S (-a) (-u)) n f b) (hn : n = 0) :
    ∃ t : ℤ, 0 ≤ t ∧ DerAt S 0 (f + t • a) (b + t*u) := by
  induction h with
  | hyp h =>
    rcases h with hs | ⟨rfl,rfl⟩
    · exact ⟨0,le_rfl,by simpa using DerAt.hyp (n := 0) hs⟩
    · exact ⟨1,by decide,by simpa using DerAt.zero (S := S) (n := 0)⟩
  | zero => exact ⟨0,le_rfl,by simpa using DerAt.zero (S := S) (n := 0)⟩
  | @add n f g b c _ _ ih jh =>
    obtain ⟨t,ht,hi⟩ := ih hn
    obtain ⟨s,hs,hj⟩ := jh hn
    refine ⟨t+s,add_nonneg ht hs,?_⟩
    rw [add_smul,add_mul,add_add_add_comm f g,add_add_add_comm b c]
    exact .add hi hj
  | @scale n f b d hd _ ih =>
    obtain ⟨t,ht,hi⟩ := ih hn
    refine ⟨d*t,mul_nonneg hd ht,?_⟩
    rw [mul_smul,← smul_add,mul_assoc,← mul_add]
    exact .scale d hd hi
  | weak _ hbc ih =>
    obtain ⟨t,ht,hi⟩ := ih hn
    exact ⟨t,ht,.weak hi (add_le_add_left hbc _)⟩
  | cut => contradiction

private theorem cap_linear (h : BoxAt S 0 lo hi) (v : ι → ℤ) :
    ∃ b, DerAt S 0 v b := by
  let b := fun i => if 0 ≤ v i then v i * hi i else v i * lo i
  have he (i) : DerAt S 0 (v i • unitV i) (b i) := by
    unfold b
    split
    next hi' => exact .scale _ hi' (h i).1
    next hi' =>
      have hs := DerAt.scale (-v i) (by omega) (h i).2
      simpa using hs
  refine ⟨∑ i, b i, ?_⟩
  simpa only [expand_units] using DerAt.sum Finset.univ _ _ he

/-- If the next integer level is impossible over the reals, one round in the
original integral rule system excludes it. Strict pointwise bounds suffice. -/
theorem real_cut {f : ι → ℤ} {b : ℤ} (hb : BoxAt S 0 lo hi)
    (h : ∀ x ∈ realFeasible S, evalK f x < (b : ℝ) + 1) : DerAt S 1 f b := by
  let T := extra S (-f) (-(b+1))
  have hb' : BoxAt T 0 lo hi := by
    have he : ∀ n g c, S g c → DerAt T n g c := fun _ _ _ hs => .hyp (.inl hs)
    exact fun i => ⟨(hb i).1.substitute he,(hb i).2.substitute he⟩
  have hem : ∀ x, x ∉ realFeasible T := by
    intro x hx
    have hl := hx (-f) (-(b+1)) (Or.inr ⟨rfl,rfl⟩)
    have hu := h x (fun g c hg => hx g c (Or.inl hg))
    simp only [evalK,Pi.neg_apply,Int.cast_neg,Int.cast_add,Int.cast_one,neg_mul,
      Finset.sum_neg_distrib] at hl hu
    linarith
  obtain ⟨t,ht,he⟩ := discharge_linear (real_refute hb' hem) rfl
  rw [zero_add] at he
  by_cases ht' : t = 0
  · subst t
    simp only [zero_smul,zero_mul,add_zero] at he
    obtain ⟨c,hc⟩ := cap_linear hb f
    by_cases hcb : c ≤ b
    · exact (hc.weak hcb).mono (by decide)
    have hh := hc.add (he.scale (c-b) (by omega))
    rw [smul_zero,add_zero,show c+(c-b)*(-1)=b by ring] at hh
    exact hh.mono (by decide)
  exact .cut t (by omega) he (by omega)

end Nightfall.GLN.Price.Cuts

/-! ## Semantic -/
/-! Equality of real Chvátal–Gomory closure and integer proof stages.
A real upper bound strictly below b+1 certifies the integer inequality b. -/
namespace Nightfall.GLN.Price.Cuts

variable {ι : Type} [Fintype ι] {S : Rules ι}
    {n : ℕ} {f : ι → ℤ} {b : ℤ} {x : ι → ℝ}

def cgClosure (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | ∀ (f : ι → ℤ) (b : ℤ), (∃ u : ℝ, u < (b : ℝ) + 1 ∧ ∀ y ∈ K, evalK f y ≤ u) →
    evalK f x ≤ (b : ℝ)}

private theorem eval_plus (f g : ι → ℤ) (x : ι → ℝ) :
    evalK (f + g) x = evalK f x + evalK g x := by
  simp [evalK,add_mul,Finset.sum_add_distrib]

private theorem eval_times (d : ℤ) (f : ι → ℤ) (x : ι → ℝ) :
    evalK (d • f) x = (d : ℝ) * evalK f x := by
  simp [evalK,Finset.mul_sum,mul_assoc]

theorem DerAt.real_sound (h : DerAt S n f b) (hn : n = 0)
    (hx : x ∈ realFeasible S) : evalK f x ≤ (b : ℝ) := by
  induction h with
  | hyp h => exact hx _ _ h
  | zero => simp [evalK]
  | add _ _ ih jh => rw [eval_plus,Int.cast_add]; exact add_le_add (ih hn) (jh hn)
  | scale d hd _ ih =>
    rw [eval_times,Int.cast_mul]
    exact mul_le_mul_of_nonneg_left (ih hn) (by exact_mod_cast hd)
  | weak _ hbc ih => exact (ih hn).trans (by exact_mod_cast hbc)
  | cut => contradiction

theorem DerAt.cg_sound (h : DerAt S n f b) (hn : n ≤ 1)
    (hx : x ∈ cgClosure (realFeasible S)) : evalK f x ≤ (b : ℝ) := by
  induction h with
  | @hyp n f b h => exact hx _ _ ⟨(b : ℝ),by linarith,fun y hy => hy _ _ h⟩
  | zero => simp [evalK]
  | add _ _ ih jh => rw [eval_plus,Int.cast_add]; exact add_le_add (ih hn) (jh hn)
  | scale d hd _ ih =>
    rw [eval_times,Int.cast_mul]
    exact mul_le_mul_of_nonneg_left (ih hn) (by exact_mod_cast hd)
  | weak _ hbc ih => exact (ih hn).trans (by exact_mod_cast hbc)
  | @cut k f b c d hd h hc _ =>
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    apply hx
    refine ⟨(b : ℝ)/d,?_,?_⟩
    · rw [div_lt_iff₀ hd',mul_comm]
      exact_mod_cast hc
    · intro y hy
      have h' := h.real_sound (by omega) hy
      rw [eval_times] at h'
      rw [le_div_iff₀ hd',mul_comm]
      exact h'

theorem realFeasible_stage_zero (S : Rules ι) :
    realFeasible (stage S 0) = realFeasible S := by
  ext x
  constructor
  · exact fun h f b hf => h _ _ (.hyp hf)
  · exact fun h f b hf => DerAt.real_sound hf rfl h

variable [DecidableEq ι] {lo hi : ι → ℤ}

theorem realFeasible_stage_one (hb : BoxAt S 0 lo hi) :
    realFeasible (stage S 1) = cgClosure (realFeasible S) := by
  ext x
  constructor
  · rintro h f b ⟨u,hu,hh⟩
    exact h _ _ (real_cut hb fun y hy => (hh y hy).trans_lt hu)
  · exact fun h f b hf => DerAt.cg_sound hf le_rfl h

theorem realFeasible_stage_succ (hb : BoxAt S 0 lo hi) (k : ℕ) :
    realFeasible (stage S (k+1)) = cgClosure (realFeasible (stage S k)) := by
  have hbk : BoxAt (stage S k) 0 lo hi := fun i =>
    ⟨.hyp ((hb i).1.mono (Nat.zero_le _)),.hyp ((hb i).2.mono (Nat.zero_le _))⟩
  have he : stage (stage S k) 1 = stage S (k+1) :=
    funext fun _ => funext fun _ => propext stage_iff
  rw [← he,realFeasible_stage_one hbk]

theorem realFeasible_stage (hb : BoxAt S 0 lo hi) (k : ℕ) :
    realFeasible (stage S k) = cgClosure^[k] (realFeasible S) := by
  induction k with
  | zero => exact realFeasible_stage_zero S
  | succ k ih => rw [realFeasible_stage_succ hb,ih,Function.iterate_succ_apply']

end Nightfall.GLN.Price.Cuts

namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Rules ι}
  {lo hi f : ι → ℤ} {b : ℤ} {k : ℕ}

/-- Integer derivations give semantic validity at the same round. -/
theorem DerAt.cg_valid (h : DerAt S k f b) (hb : BoxAt S 0 lo hi) :
    ∀ x ∈ cgClosure^[k] (realFeasible S), evalK f x ≤ (b : ℝ) := by
  rw [← realFeasible_stage hb]
  exact fun x hx => hx _ _ h

/-- Semantic validity of one integer inequality yields a literal derivation
at most one round later. The final division is counted. -/
theorem cg_valid_to_der (hb : BoxAt S 0 lo hi)
    (h : ∀ x ∈ cgClosure^[k] (realFeasible S), evalK f x ≤ (b : ℝ)) :
    DerAt S (k+1) f b := by
  rw [← realFeasible_stage hb] at h
  have hbk : BoxAt (stage S k) 0 lo hi := fun i =>
    ⟨.hyp ((hb i).1.mono (Nat.zero_le _)),.hyp ((hb i).2.mono (Nat.zero_le _))⟩
  exact (real_cut hbk (b := b) (f := f) fun x hx => by linarith [h x hx]).of_stage

end Nightfall.GLN.Price.Cuts

/-! ## Overhead -/
/-! A one-round semantic collapse with exact integer proof depth two.
The three offers identify the last three coordinates with four times
the three pairwise sums of the first three coordinates. -/
namespace Nightfall.GLN.Price.Cuts.Overhead

def row : Fin 3 → Fin 6 → ℤ :=
  ![unitV 0 + unitV 1, unitV 0 + unitV 2, unitV 1 + unitV 2]

def tail : Fin 3 → Fin 6 := ![3,4,5]
def offer (i : Fin 3) : Fin 6 → ℤ := unitV (tail i) - (4 : ℤ) • row i
def S : Rules (Fin 6) := premises 3 offer (fun _ => (0 : ℚ)) 0

def weight (f : Fin 6 → ℤ) : ℤ :=
  |f 0 + f 1 - f 2 + 8 * f 3| + |f 0 - f 1 + f 2 + 8 * f 4| +
  |-f 0 + f 1 + f 2 + 8 * f 5|

def total (f : Fin 6 → ℤ) : ℤ := f 0 + f 1 + f 2

variable {f g : Fin 6 → ℤ} {b c : ℤ} {n : ℕ}

private theorem weight_add (f g : Fin 6 → ℤ) : weight (f+g) ≤ weight f + weight g := by
  have ha := abs_add_le (f 0 + f 1 - f 2 + 8 * f 3) (g 0 + g 1 - g 2 + 8 * g 3)
  have hb := abs_add_le (f 0 - f 1 + f 2 + 8 * f 4) (g 0 - g 1 + g 2 + 8 * g 4)
  have hc := abs_add_le (-f 0 + f 1 + f 2 + 8 * f 5) (-g 0 + g 1 + g 2 + 8 * g 5)
  simp only [weight,Pi.add_apply]
  rw [show f 0 + g 0 + (f 1 + g 1) - (f 2 + g 2) + 8 * (f 3 + g 3) =
      f 0 + f 1 - f 2 + 8 * f 3 + (g 0 + g 1 - g 2 + 8 * g 3) by ring,
    show f 0 + g 0 - (f 1 + g 1) + (f 2 + g 2) + 8 * (f 4 + g 4) =
      f 0 - f 1 + f 2 + 8 * f 4 + (g 0 - g 1 + g 2 + 8 * g 4) by ring,
    show -(f 0 + g 0) + (f 1 + g 1) + (f 2 + g 2) + 8 * (f 5 + g 5) =
      -f 0 + f 1 + f 2 + 8 * f 5 + (-g 0 + g 1 + g 2 + 8 * g 5) by ring]
  omega

private theorem weight_scale (f : Fin 6 → ℤ) {d : ℤ} (hd : 0 ≤ d) :
    weight (d • f) = d * weight f := by
  simp only [weight,Pi.smul_apply,smul_eq_mul]
  rw [show d*f 0 + d*f 1 - d*f 2 + 8*(d*f 3) = d*(f 0 + f 1 - f 2 + 8*f 3) by ring,
    show d*f 0 - d*f 1 + d*f 2 + 8*(d*f 4) = d*(f 0 - f 1 + f 2 + 8*f 4) by ring,
    show -(d*f 0) + d*f 1 + d*f 2 + 8*(d*f 5) = d*(-f 0 + f 1 + f 2 + 8*f 5) by ring,
    abs_mul,abs_mul,abs_mul,abs_of_nonneg hd]
  ring

private theorem weight_hyp (h : S f b) : 3 * weight f ≤ 8 * b := by
  rcases h with (⟨rfl,i,rfl|rfl⟩|⟨rfl,i,_,rfl|rfl⟩) <;> fin_cases i <;> decide

theorem linear_bound (h : DerAt S n f b) (hn : n = 0) : 3 * weight f ≤ 8 * b := by
  induction h with
  | hyp h => exact weight_hyp h
  | zero => decide
  | @add n f g b c _ _ hi hj => have := weight_add f g; linarith [hi hn,hj hn]
  | scale d hd _ hi =>
    rw [weight_scale _ hd]
    linarith [mul_le_mul_of_nonneg_left (hi hn) hd]
  | weak _ h hi => linarith [hi hn]
  | cut => contradiction

private theorem even_of_weight (h : 3 * weight f < 8) : 2 ∣ total f := by
  unfold weight at h
  unfold total
  by_contra hn
  have ha : 0 < |f 0 + f 1 - f 2 + 8 * f 3| := abs_pos.mpr (by omega)
  have hb : 0 < |f 0 - f 1 + f 2 + 8 * f 4| := abs_pos.mpr (by omega)
  have hc : 0 < |-f 0 + f 1 + f 2 + 8 * f 5| := abs_pos.mpr (by omega)
  omega

private theorem rhs_nonneg (h : DerAt S n f b) : 0 ≤ b := by
  have hv : Valid S 0 := by
    intro v u hu
    rcases hu with (⟨rfl,_⟩|⟨rfl,_⟩) <;> simp [pairZ]
  simpa [pairZ] using sound h.forget hv

theorem even_at_one (h : DerAt S n f b) (hn : n ≤ 1) (hb : b = 0) : 2 ∣ total f := by
  induction h with
  | hyp h => apply even_of_weight; have := weight_hyp h; omega
  | zero => decide
  | @add n f g b c hf hg hi hj =>
    have h1 := rhs_nonneg hf
    have h2 := rhs_nonneg hg
    rw [show total (f+g) = total f + total g by simp [total]; ring]
    exact dvd_add (hi hn (by omega)) (hj hn (by omega))
  | @scale n f b d hd h hi =>
    rw [show total (d • f) = d * total f by simp [total]; ring]
    rcases mul_eq_zero.mp hb with rfl|he
    · simp
    · exact dvd_mul_of_dvd_right (hi hn he) _
  | weak h hle hi =>
    have := rhs_nonneg h
    exact hi hn (by omega)
  | @cut n f b c d hd h hlt _ =>
    apply even_of_weight
    have h0 := linear_bound h (by omega)
    rw [weight_scale _ hd.le] at h0
    apply (mul_lt_mul_iff_right₀ hd).mp
    subst c
    linarith

private theorem plus (i : Fin 3) (k : ℕ) : DerAt S k (offer i) 0 :=
  .hyp (.inr ⟨rfl,i,le_rfl,.inl rfl⟩)

private theorem minus (i : Fin 3) (k : ℕ) : DerAt S k (-offer i) 0 :=
  .hyp (.inr ⟨rfl,i,le_rfl,.inr rfl⟩)

theorem row_at_one (i : Fin 3) :
    DerAt S 1 (row i) 0 ∧ DerAt S 1 (-row i) 0 := by
  have hp : DerAt S 0 (unitV (tail i)) 3 := .hyp (.inl ⟨rfl,tail i,.inl rfl⟩)
  have hn : DerAt S 0 (-unitV (tail i)) 3 := .hyp (.inl ⟨rfl,tail i,.inr rfl⟩)
  refine ⟨.cut (b := 3) 4 (by decide) ?_ (by decide),
    .cut (b := 3) 4 (by decide) ?_ (by decide)⟩
  · rw [show (4 : ℤ) • row i = -offer i + unitV (tail i) by unfold offer; abel]
    exact (minus i 0).add hp
  · rw [show (4 : ℤ) • (-row i) = offer i + -unitV (tail i) by unfold offer; abel]
    exact (plus i 0).add hn

theorem tail_at_one (i : Fin 3) :
    DerAt S 1 (unitV (tail i)) 0 ∧ DerAt S 1 (-unitV (tail i)) 0 := by
  have hp := (plus i 1).add ((row_at_one i).1.scale 4 (by decide))
  have hn := (minus i 1).add ((row_at_one i).2.scale 4 (by decide))
  refine ⟨?_,?_⟩
  · simpa only [offer,sub_add_cancel,mul_zero,add_zero] using hp
  · rw [show -unitV (tail i) = -offer i + (4 : ℤ) • (-row i) by unfold offer; abel]
    exact hn

private theorem scale_both (h : DerAt S 1 f 0 ∧ DerAt S 1 (-f) 0) (a : ℤ) :
    DerAt S 1 (a • f) 0 := by
  rcases le_total 0 a with h'|h'
  · simpa only [mul_zero] using h.1.scale a h'
  · simpa only [neg_smul,smul_neg,neg_neg,mul_zero] using h.2.scale (-a) (neg_nonneg.mpr h')

theorem one_iff_even (f : Fin 6 → ℤ) : DerAt S 1 f 0 ↔ 2 ∣ total f := by
  refine ⟨fun h => even_at_one h le_rfl rfl,?_⟩
  rintro ⟨a,ha⟩
  unfold total at ha
  have h := (((((scale_both (row_at_one 0) (a-f 2)).add
    (scale_both (row_at_one 1) (a-f 1))).add
    (scale_both (row_at_one 2) (a-f 0))).add
    (scale_both (tail_at_one 0) (f 3))).add
    (scale_both (tail_at_one 1) (f 4))).add
    (scale_both (tail_at_one 2) (f 5))
  have he : (a-f 2) • row 0 + (a-f 1) • row 1 + (a-f 0) • row 2 +
      (f 3) • unitV (tail 0) + (f 4) • unitV (tail 1) + (f 5) • unitV (tail 2) = f := by
    funext i
    fin_cases i <;> norm_num [row,unitV,tail] <;> omega
  rwa [he] at h

theorem twice_at_one (f : Fin 6 → ℤ) : DerAt S 1 ((2 : ℤ) • f) 0 := by
  apply (one_iff_even _).mpr
  refine ⟨total f,?_⟩
  simp [total]
  ring

theorem all_at_two (f : Fin 6 → ℤ) : DerAt S 2 f 0 :=
  .cut 2 (by decide) (twice_at_one f) (by decide)

theorem odd_rank_two (hodd : ¬ 2 ∣ total f) :
    IsLeast {n : ℕ | DerAt S n f 0} 2 := by
  refine ⟨all_at_two f,?_⟩
  intro n h
  by_contra hn
  exact hodd (even_at_one h (by omega) rfl)

/-- Real points respecting all integral linear consequences at depth n. -/
def RealStage (n : ℕ) (x : Fin 6 → ℝ) : Prop :=
  ∀ (f : Fin 6 → ℤ) (b : ℤ), DerAt S n f b → ∑ i, x i * (f i : ℝ) ≤ (b : ℝ)

theorem stage_one_iff (x : Fin 6 → ℝ) : RealStage 1 x ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hp : x i * 2 ≤ (0 : ℝ) := by
      simpa [unitV] using h _ _ (twice_at_one (unitV i))
    have hn : x i * (-2) ≤ (0 : ℝ) := by
      simpa [unitV] using h _ _ (twice_at_one (-unitV i))
    change x i = 0
    linarith
  · rintro rfl f b h
    simpa using (show (0 : ℝ) ≤ b by exact_mod_cast rhs_nonneg h)

/-- A point with first entry 1/2 and tail (2,2,0) survives the original system. -/
theorem nonzero_stage_zero :
    ∃ x, RealStage 0 x ∧ x 0 ≠ 0 := by
  let x : Fin 6 → ℝ := ![1/2,0,0,2,2,0]
  refine ⟨x,?_,by norm_num [x]⟩
  intro f b h
  have ha := abs_le.mp (le_refl |f 0 + f 1 - f 2 + 8 * f 3|)
  have hb := abs_le.mp (le_refl |f 0 - f 1 + f 2 + 8 * f 4|)
  have hc := abs_nonneg (-f 0 + f 1 + f 2 + 8 * f 5)
  have hi := linear_bound h rfl
  unfold weight at hi
  have hh : f 0 + 4 * f 3 + 4 * f 4 ≤ 2*b := by
    have := rhs_nonneg h
    omega
  have he : (f 0 : ℝ) + 4 * f 3 + 4 * f 4 ≤ 2*b := by exact_mod_cast hh
  norm_num [x, Fin.sum_univ_succ]
  linarith

/-- Real collapse occurs exactly at stage one. A literal integral target
inequality can require a second cut, because no division is free. -/
theorem sharp_overhead :
    IsLeast {n : ℕ | ∀ x, RealStage n x → x = 0} 1 ∧
    IsLeast {n : ℕ | DerAt S n (unitV 0) 0} 2 ∧
    IsLeast {n : ℕ | ∀ f, DerAt S n f 0} 2 := by
  have hodd : ¬ 2 ∣ total (unitV 0) := by decide
  refine ⟨⟨fun x => (stage_one_iff x).mp,?_⟩, odd_rank_two hodd,
    ⟨all_at_two,fun n hn => (odd_rank_two hodd).2 (hn _)⟩⟩
  intro n hn
  by_contra hlt
  have he : n = 0 := by omega
  subst n
  obtain ⟨x,hx,hh⟩ := nonzero_stage_zero
  exact hh (congrFun (hn x hx) 0)

end Nightfall.GLN.Price.Cuts.Overhead

/-! ## SemSharp -/
/-! The one-round gap between closure and literal derivation is sharp. -/
namespace Nightfall.GLN.Price.Cuts.Overhead

theorem realStage_iff (k : ℕ) (x : Fin 6 → ℝ) :
    RealStage k x ↔ x ∈ cgClosure^[k] (realFeasible S) := by
  have hb : BoxAt S 0 (fun _ => -3) (fun _ => 3) := signed_box_at
  rw [← realFeasible_stage hb]
  simp only [realFeasible,Set.mem_ofPred_eq,stage,evalK,RealStage,mul_comm]

theorem semantic_gap :
    IsLeast {k : ℕ | cgClosure^[k] (realFeasible S) = {0}} 1 ∧
    IsLeast {k : ℕ | DerAt S k (unitV 0) 0} 2 := by
  refine ⟨⟨?_,?_⟩,sharp_overhead.2.1⟩
  · change cgClosure^[1] (realFeasible S) = {0}
    ext x
    rw [← realStage_iff,stage_one_iff,Set.mem_singleton_iff]
  · intro k hk
    change cgClosure^[k] (realFeasible S) = {0} at hk
    apply sharp_overhead.1.2
    intro x hx
    rw [realStage_iff,hk,Set.mem_singleton_iff] at hx
    exact hx

end Nightfall.GLN.Price.Cuts.Overhead

/-! ## Squeeze -/
/-! A finite pigeonhole argument for the symmetric quotient. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts

variable {J ι : Type} [Fintype J]

/-- Simultaneous approximation using m boxes per coordinate, including the
zero-dimensional case. The error bound is strict. -/
theorem simultaneous_boxes (a : J → ℝ) {m : ℕ} (hm : 0 < m) :
    ∃ (q : ℕ) (b : J → ℤ), 0 < q ∧ q ≤ m ^ Fintype.card J ∧
      ∀ i, |(q : ℝ) * a i - (b i : ℝ)| < 1 / (m : ℝ) := by
  classical
  let N := m ^ Fintype.card J
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let t := fun (j : ℕ) (i : J) => (m : ℝ) * Int.fract ((j : ℝ) * a i)
  have ht (j : ℕ) (i : J) : 0 ≤ t j i :=
    mul_nonneg hm'.le (Int.fract_nonneg _)
  let f : Fin (N+1) → J → Fin m := fun j i =>
    ⟨⌊t j.val i⌋₊,(Nat.floor_lt (ht _ _)).mpr
      ((mul_lt_of_lt_one_right hm' (Int.fract_lt_one _)))⟩
  have hhit : ∃ j k : Fin (N+1), k < j ∧ f j = f k := by
    obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simp [N])
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨k,j,h,he.symm⟩
    · exact ⟨j,k,h,he⟩
  obtain ⟨j,k,hjk,he⟩ := hhit
  refine ⟨j.val - k.val, fun i => ⌊(j.val : ℝ) * a i⌋ - ⌊(k.val : ℝ) * a i⌋,
    Nat.sub_pos_of_lt hjk, le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ j.isLt), ?_⟩
  intro i
  have fe : ⌊t j.val i⌋₊ = ⌊t k.val i⌋₊ := congrArg Fin.val (congrFun he i)
  have h1 := Nat.floor_le (ht j.val i)
  have h2 := Nat.floor_le (ht k.val i)
  have h3 := Nat.lt_floor_add_one (t j.val i)
  have h4 := Nat.lt_floor_add_one (t k.val i)
  rw [fe] at h1 h3
  rw [Nat.cast_sub (Nat.le_of_lt (show k.val < j.val from hjk)),Int.cast_sub,
    lt_div_iff₀ hm', ← abs_of_pos hm', ← abs_mul]
  unfold t at h1 h2 h3 h4
  simp only [Int.fract] at h1 h2 h3 h4
  rw [abs_lt]
  constructor <;> linarith

variable {K : Set (ι → ℝ)}

/-- An absolutely convex combination is in the original symmetric body. -/
theorem symmetric_sum (hK : Convex ℝ K) (h0 : 0 ∈ K) (hneg : ∀ v ∈ K, -v ∈ K)
    (u : J → ι → ℝ) (hu : ∀ i, u i ∈ K) (a : J → ℝ)
    (ha : ∑ i, |a i| ≤ 1) : ∑ i, a i • u i ∈ K := by
  let w : Option J → ℝ := fun
    | none => 1 - ∑ i, |a i|
    | some i => |a i|
  let y : Option J → ι → ℝ := fun
    | none => 0
    | some i => if 0 ≤ a i then u i else -u i
  have hw (j : Option J) (_ : j ∈ Finset.univ) : 0 ≤ w j := by
    cases j with
    | none => exact sub_nonneg.mpr ha
    | some i => exact abs_nonneg _
  have hy (j : Option J) (_ : j ∈ Finset.univ) : y j ∈ K := by
    cases j with
    | none => exact h0
    | some i =>
      by_cases h : 0 ≤ a i
      · simpa only [y,h,ite_true] using hu i
      · simpa only [y,h,ite_false] using hneg _ (hu i)
  have he : ∑ j, w j = 1 := by simp [Fintype.sum_option,w]
  have hs := hK.sum_mem hw he hy
  have hs' (i : J) : w (some i) • y (some i) = a i • u i := by
    by_cases h : 0 ≤ a i
    · simp [w,y,h,abs_of_nonneg h]
    · simp [w,y,h,abs_of_neg (lt_of_not_ge h)]
  rw [Fintype.sum_option] at hs
  simpa only [hs',show y none = 0 from rfl,smul_zero,zero_add] using hs

def intSpan (K : Set (ι → ℝ)) : Submodule ℝ (ι → ℝ) :=
  generated ℝ {w | integral ℝ w ∈ K}

/-- Parametric quotient bound. Independence is unnecessary, so any spanning family
of integral points can be used. -/
theorem quotient_squeeze_of_boxes (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hneg : ∀ v ∈ K, -v ∈ K) (v : J → ι → ℤ) (hv : ∀ i, integral ℝ (v i) ∈ K)
    {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s)
    (hbudget : (m : ℝ) ^ Fintype.card J / s + (Fintype.card J : ℝ) / m ≤ 1)
    {x : ι → ℝ} {z : ι → ℤ} (hx : s • x ∈ K)
    (hV : x - integral ℝ z ∈ Submodule.span ℝ (Set.range (integral ℝ ∘ v))) :
    integral ℝ z ∈ intSpan K := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hV
  simp only [Function.comp_apply] at ha
  obtain ⟨q,b,hq,hqm,hb⟩ := simultaneous_boxes a hm
  let u : Option J → ι → ℝ := fun
    | none => s • x
    | some i => integral ℝ (v i)
  let c : Option J → ℝ := fun
    | none => (q : ℝ) / s
    | some i => (b i : ℝ) - (q : ℝ) * a i
  have hu (j : Option J) : u j ∈ K := by
    cases j with
    | none => exact hx
    | some i => exact hv i
  have hc : ∑ j, |c j| ≤ 1 := by
    rw [Fintype.sum_option]
    refine le_trans (add_le_add ?_ ?_) hbudget
    · change |(q : ℝ) / s| ≤ _
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hqm) hs.le
    · have h : ∑ i, |c (some i)| ≤ ∑ _ : J, 1 / (m : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        change |(b i : ℝ) - (q : ℝ) * a i| ≤ _
        rw [abs_sub_comm]
        exact (hb i).le
      simpa [div_eq_mul_inv] using h
  have hp := symmetric_sum hK h0 hneg u hu c hc
  rw [Fintype.sum_option] at hp
  let d : ι → ℤ := fun i => (q : ℤ) * z i + ∑ j, b j * v j i
  have he : c none • u none + ∑ i, c (some i) • u (some i) = integral ℝ d := by
    change ((q : ℝ) / s) • s • x +
      ∑ i, ((b i : ℝ) - (q : ℝ) * a i) • integral ℝ (v i) = _
    simp only [smul_smul,div_mul_cancel₀ _ hs.ne',sub_smul,Finset.sum_sub_distrib]
    have haux : ∑ i, ((q : ℝ) * a i) • integral ℝ (v i) =
        (q : ℝ) • (x - integral ℝ z) := by rw [← ha,Finset.smul_sum]; simp [smul_smul]
    rw [haux]
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      integral,d,Int.cast_add,Int.cast_mul,Int.cast_sum,Int.cast_natCast]
    ring
  rw [he] at hp
  have hd : integral ℝ d ∈ intSpan K := Submodule.subset_span ⟨d,hp,rfl⟩
  have hsum : (∑ i, (b i : ℝ) • integral ℝ (v i)) ∈ intSpan K :=
    Submodule.sum_mem _ fun i _ => (intSpan K).smul_mem _
      (Submodule.subset_span ⟨v i,hv i,rfl⟩)
  have hg : (q : ℝ) • integral ℝ z =
      integral ℝ d - ∑ i, (b i : ℝ) • integral ℝ (v i) := by
    ext i
    simp [integral,d,Finset.sum_apply]
  apply ((intSpan K).smul_mem_iff (show (q : ℝ) ≠ 0 from by positivity)).mp
  rw [hg]
  exact (intSpan K).sub_mem hd hsum

/-- Symmetric quotient bound at 2(2r)^r. When r=0 the power 0^0 equals one. -/
theorem quotient_squeeze (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hneg : ∀ v ∈ K, -v ∈ K) (v : J → ι → ℤ) (hv : ∀ i, integral ℝ (v i) ∈ K)
    {x : ι → ℝ} {z : ι → ℤ}
    (hx : (2 * (2 * (Fintype.card J : ℝ)) ^ Fintype.card J) • x ∈ K)
    (hV : x - integral ℝ z ∈ Submodule.span ℝ (Set.range (integral ℝ ∘ v))) :
    integral ℝ z ∈ intSpan K := by
  by_cases h : Fintype.card J = 0
  · refine quotient_squeeze_of_boxes hK h0 hneg v hv (m := 1) (by decide) ?_ ?_ hx hV
    · simp [h]
    · rw [h]; norm_num
  have hr : 0 < Fintype.card J := Nat.pos_of_ne_zero h
  refine quotient_squeeze_of_boxes hK h0 hneg v hv (m := 2 * Fintype.card J)
    (by positivity) (by positivity) ?_ hx hV
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- Using r+1 boxes per coordinate gives the optimized scale (r+1)^(r+1). -/
theorem quotient_squeeze_plus (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hneg : ∀ v ∈ K, -v ∈ K) (v : J → ι → ℤ) (hv : ∀ i, integral ℝ (v i) ∈ K)
    {x : ι → ℝ} {z : ι → ℤ}
    (hx : ((Fintype.card J : ℝ) + 1) ^ (Fintype.card J + 1) • x ∈ K)
    (hV : x - integral ℝ z ∈ Submodule.span ℝ (Set.range (integral ℝ ∘ v))) :
    integral ℝ z ∈ intSpan K := by
  refine quotient_squeeze_of_boxes hK h0 hneg v hv (m := Fintype.card J + 1)
    (by positivity) (by positivity) ?_ hx hV
  push_cast
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

variable [Fintype ι]

/-- Select a spanning family from the integral points themselves. -/
theorem intSpan_basis (K : Set (ι → ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ι → ℤ),
      Fintype.card I = Module.finrank ℝ (intSpan K) ∧
      (∀ i, integral ℝ (v i) ∈ K) ∧
      Submodule.span ℝ (Set.range (integral ℝ ∘ v)) = intSpan K := by
  classical
  let S := integral ℝ '' {w | integral ℝ w ∈ K}
  obtain ⟨t,ht,hc,hs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have h (i : ↥t) : ∃ w : ι → ℤ, integral ℝ w ∈ K ∧ integral ℝ w = i.val := ht i.property
  choose v hv he using h
  have hr : Set.range (integral ℝ ∘ v) = (t : Set (ι → ℝ)) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      rw [Function.comp_apply,he]
      exact i.property
    · exact fun hw => ⟨⟨w,hw⟩,he _⟩
  refine ⟨↥t,inferInstance,v,?_,hv,?_⟩
  · rw [Fintype.card_coe,hc]
    rfl
  · rw [hr]
    exact hs

/-- In the quotient by the span of the surviving integral points, the dilation
by (r+1)^(r+1) of the quotient lattice meets the projected body only at zero. -/
theorem quotient_squeeze_rank (hK : Convex ℝ K) (h0 : 0 ∈ K)
    (hneg : ∀ v ∈ K, -v ∈ K) {x : ι → ℝ} {z : ι → ℤ}
    (hx : ((Module.finrank ℝ (intSpan K) : ℝ) + 1) ^
      (Module.finrank ℝ (intSpan K) + 1) • x ∈ K)
    (hV : x - integral ℝ z ∈ intSpan K) : integral ℝ z ∈ intSpan K := by
  obtain ⟨I,hI,v,hc,hv,hs⟩ := intSpan_basis K
  refine quotient_squeeze_plus (x := x) hK h0 hneg v hv ?_ ?_
  · rw [hc]; exact hx
  · rw [hs]; exact hV

/-- The quotient formulation for any chosen coordinates on the quotient.
The image of the body meets the scaled image of the integer lattice only at zero. -/
theorem quotient_intersection {E : Type} [AddCommGroup E] [Module ℝ E]
    (hK : Convex ℝ K) (h0 : 0 ∈ K) (hneg : ∀ v ∈ K, -v ∈ K)
    (p : (ι → ℝ) →ₗ[ℝ] E) (hp : LinearMap.ker p = intSpan K) :
    (p '' K) ∩ Set.range (fun z : ι → ℤ =>
      ((Module.finrank ℝ (intSpan K) : ℝ) + 1) ^
      (Module.finrank ℝ (intSpan K) + 1) • p (integral ℝ z)) = {0} := by
  let s := ((Module.finrank ℝ (intSpan K) : ℝ) + 1) ^
    (Module.finrank ℝ (intSpan K) + 1)
  have hs : s ≠ 0 := by unfold s; positivity
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,z,hz⟩
    change s • p (integral ℝ z) = p x at hz
    have he : s • s⁻¹ • x ∈ K := by rw [smul_inv_smul₀ hs]; exact hx
    have hv : s⁻¹ • x - integral ℝ z ∈ intSpan K := by
      rw [← hp,LinearMap.mem_ker,map_sub,map_smul,← hz,inv_smul_smul₀ hs,sub_self]
    have hm := quotient_squeeze_rank hK h0 hneg he hv
    rw [← hp,LinearMap.mem_ker] at hm
    rw [Set.mem_singleton_iff,← hz,hm,smul_zero]
  · rintro rfl
    refine ⟨⟨0,h0,map_zero p⟩,0,?_⟩
    change s • p (integral ℝ (0 : ι → ℤ)) = 0
    rw [show integral ℝ (0 : ι → ℤ) = 0 from by ext; simp [integral],map_zero,smul_zero]

end Nightfall.GLN.Price.Cuts
end

/-! ## Energy -/
/-! A finite second moment estimate for rounding linear combinations. -/
namespace Nightfall.GLN.Price.Cuts

variable {J ι : Type} [Fintype ι]

private theorem round_step (a : ℝ) (v y : ι → ℝ) :
    ∃ n : ℤ, ∑ i, ((a - (n : ℝ)) * v i + y i)^2 ≤
      ∑ i, (y i)^2 + (∑ i, (v i)^2) / 4 := by
  let t := a - (⌊a⌋ : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le a)
  have hs : 0 < 1-t := by unfold t; linarith [Int.lt_floor_add_one a]
  have he : (1-t) * (∑ i, (t * v i + y i)^2) +
      t * (∑ i, ((t-1) * v i + y i)^2) =
      ∑ i, (y i)^2 + t*(1-t) * (∑ i, (v i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hv : t*(1-t) * (∑ i, (v i)^2) ≤ (∑ i, (v i)^2) / 4 := by
    have ha : t * (1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ ∑ i, (v i)^2 from
      Finset.sum_nonneg fun i _ => sq_nonneg (v i))
    linarith
  by_cases h : (∑ i, (t * v i + y i)^2) ≤ ∑ i, (y i)^2 + (∑ i, (v i)^2) / 4
  · exact ⟨⌊a⌋,h⟩
  refine ⟨⌊a⌋+1,?_⟩
  simp only [Int.cast_add,Int.cast_one,← sub_sub]
  change (∑ i, ((t-1)*v i+y i)^2) ≤ _
  by_contra! h'
  linarith only [he, hv, mul_lt_mul_of_pos_left (not_le.mp h) hs,
    mul_le_mul_of_nonneg_left h'.le ht]

private theorem round_energy_aux (a : J → ℝ) (v : J → ι → ℝ) (s : Finset J) :
    ∃ b : J → ℤ, ∑ i, (∑ j ∈ s, (a j - (b j : ℝ)) * v j i)^2 ≤
      (∑ j ∈ s, ∑ i, (v j i)^2) / 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨b,hb⟩ := ih
    let y := fun i => ∑ k ∈ s, (a k - (b k : ℝ)) * v k i
    obtain ⟨n,hn⟩ := round_step (a j) (v j) y
    refine ⟨Function.update b j n,?_⟩
    have he (i : ι) : ∑ k ∈ s, (a k - ((Function.update b j n) k : ℝ)) * v k i = y i := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Function.update_of_ne (show k ≠ j from fun h => hj (h ▸ hk))]
    simp only [Finset.sum_insert hj, Function.update_self, he]
    have hb' : (∑ i, (y i)^2) ≤ (∑ k ∈ s, ∑ i, (v k i)^2) / 4 := hb
    linarith only [hb',hn]

theorem round_energy [Fintype J] (a : J → ℝ) (v : J → ι → ℝ)
    (B : ℝ) (hv : ∀ j i, |v j i| ≤ B) :
    ∃ b : J → ℤ, ∑ i, (∑ j, (a j - (b j : ℝ)) * v j i)^2 ≤
      (Fintype.card ι : ℝ) * Fintype.card J * B^2 / 4 := by
  obtain ⟨b,hb⟩ := round_energy_aux a v Finset.univ
  refine ⟨b,hb.trans ?_⟩
  have h : (∑ j, ∑ i, (v j i)^2) ≤ ∑ _j : J, ∑ _i : ι, B^2 := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv j i) _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith

end Nightfall.GLN.Price.Cuts

/-! ## Count -/
/-! A finite encoding of rounded vectors with bounded total coordinate error. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι]

def smallCodes (ι : Type) [Fintype ι] :=
  {a : ι → Fin (Fintype.card ι + 1) // ∑ i, (a i).val ≤ Fintype.card ι}

instance (ι : Type) [Fintype ι] : Fintype (smallCodes ι) := by
  classical
  unfold smallCodes
  infer_instance

theorem smallCodes_card (ι : Type) [Fintype ι] :
    Fintype.card (smallCodes ι) ≤ 4 ^ Fintype.card ι := by
  classical
  let d := Fintype.card ι
  let w := fun (a : ι → Fin (d+1)) => ∏ i, (1/2 : ℚ) ^ (a i).val
  have hsum : ∑ a, w a ≤ (2:ℚ)^d := by
    have aux : ∑ j : Fin (d+1), (1/2 : ℚ) ^ j.val ≤ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (1/2:ℚ)^i),geom_sum_eq (by norm_num)]
      rw [div_le_iff_of_neg (by norm_num : (1/2:ℚ)-1 < 0)]
      linarith [show 0 ≤ (1/2:ℚ)^(d+1) by positivity]
    unfold w
    rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin (d+1)) => (1/2:ℚ)^j.val)]
    simp only [Finset.prod_const,Finset.card_univ]
    exact pow_le_pow_left₀ (by positivity) aux d
  let s := Finset.univ.filter (fun (a : ι → Fin (d+1)) => ∑ i,(a i).val ≤ d)
  have low : (s.card:ℚ) * (1/2:ℚ)^d ≤ 2^d := by
    calc
      _ = ∑ _a ∈ s, (1/2:ℚ)^d := by simp
      _ ≤ ∑ a ∈ s, w a := Finset.sum_le_sum fun a ha => by
        rw [show w a = (1/2:ℚ) ^ ∑ i,(a i).val from Finset.prod_pow_eq_pow_sum _ _ _]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a, w a := Finset.sum_le_univ_sum_of_nonneg fun a => by unfold w; positivity
      _ ≤ _ := hsum
  have hc : Fintype.card (smallCodes ι) = s.card := by
    unfold smallCodes
    exact Fintype.card_subtype _
  rw [hc]
  have h : (s.card:ℚ) ≤ 4^d := by
    apply (mul_le_mul_iff_left₀ (show (0:ℚ) < (1/2)^d by positivity)).mp
    rw [← mul_pow]
    norm_num
    exact low
  exact_mod_cast h

def capacity (d r : ℕ) : ℕ := (8 * (r.sqrt + 1)) ^ d

theorem code_collision {X : Type} [Fintype X] (a : X → ι → ℕ) (sign : X → ι → Bool)
    {t : ℕ} (ht : 0 < t)
    (ha : ∀ x, ∑ i, a x i ≤ t * Fintype.card ι)
    (hx : (8*t)^Fintype.card ι < Fintype.card X) :
    ∃ x y, x ≠ y ∧ a x = a y ∧ sign x = sign y := by
  classical
  let d := Fintype.card ι
  have hi (x : X) : ∑ i, a x i / t ≤ d := by
    apply (Nat.mul_le_mul_left_iff ht).mp
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun i _ => Nat.mul_div_le (a x i) t) (ha x)
  let q (x : X) (i : ι) : Fin (d+1) := ⟨a x i / t,Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := fun j => a x j / t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (hi x))⟩
  let b (x : X) : smallCodes ι := ⟨q x,hi x⟩
  let rest (x : X) (i : ι) : Fin t := ⟨a x i % t, Nat.mod_lt _ ht⟩
  let f := fun x => (b x,rest x,sign x)
  obtain ⟨x,y,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    refine lt_of_le_of_lt ?_ hx
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    refine le_trans (Nat.mul_le_mul_right _ (smallCodes_card ι)) ?_
    rw [← mul_pow,← mul_pow]
    exact le_of_eq (by ring))
  obtain ⟨hb,hrest,hs⟩ := (show b x = b y ∧ rest x = rest y ∧ sign x = sign y by
    simpa only [f,Prod.mk.injEq] using he)
  refine ⟨x,y,hn,?_,hs⟩
  funext i
  have hq : a x i / t = a y i / t := congrArg Fin.val (congrFun (congrArg Subtype.val hb) i)
  have hr : a x i % t = a y i % t := congrArg Fin.val (congrFun hrest i)
  exact (Nat.mod_add_div _ t).symm.trans (by rw [hq,hr,Nat.mod_add_div])

end Nightfall.GLN.Price.Cuts
end

/-! ## Collision -/
/-! Box-specific simultaneous approximation via bounded second moments. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι J : Type} [Fintype ι] [Fintype J] {r : ℕ} {B : ℝ}

theorem energy_size (hB : 0 < B) (e : ι → ℝ)
    (h : ∑ i, (e i)^2 ≤ (Fintype.card ι : ℝ) * r * B^2 / 4) :
    ∑ i, ⌊2 * |e i| / B⌋₊ ≤ (r.sqrt + 1) * Fintype.card ι := by
  let t : ℝ := (r.sqrt : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  have hrt : (r : ℝ) ≤ t ^ 2 := by
    unfold t
    rw [sq]
    exact_mod_cast (Nat.lt_succ_sqrt r).le
  have hpoint (i : ι) : (⌊2 * |e i| / B⌋₊ : ℝ) * (2 * t * B^2) ≤
      4 * (e i)^2 + t^2 * B^2 := by
    have hm : (⌊2 * |e i| / B⌋₊ : ℝ) * B ≤ 2 * |e i| :=
      (le_div_iff₀ hB).mp (Nat.floor_le (by positivity))
    have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2 * t * B by positivity)
    nlinarith [sq_nonneg (2 * |e i| - t * B), sq_abs (e i)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hh
  have hd : (∑ i, (⌊2 * |e i| / B⌋₊ : ℝ)) ≤ t * Fintype.card ι := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2 * t * B^2 by positivity)).mp
    have hrt' := mul_le_mul_of_nonneg_right hrt
      (show 0 ≤ (Fintype.card ι : ℝ) * B^2 by positivity)
    linarith
  unfold t at hd
  exact_mod_cast hd

theorem energy_collision {X : Type} [Fintype X] (e : X → ι → ℝ)
    (hB : 0 < B) (he : ∀ x, ∑ i, (e x i)^2 ≤ (Fintype.card ι : ℝ) * r * B^2 / 4)
    (hX : capacity (Fintype.card ι) r < Fintype.card X) :
    ∃ x y, x ≠ y ∧ ∀ i, |e x i - e y i| < B/2 := by
  classical
  obtain ⟨x,y,hne,ha,hs⟩ := code_collision
    (fun x i => ⌊2 * |e x i| / B⌋₊) (fun x i => decide (0 ≤ e x i))
    (Nat.succ_pos r.sqrt) (fun x => energy_size hB _ (he x)) hX
  refine ⟨x,y,hne,fun i => ?_⟩
  have h : ⌊2 * |e x i| / B⌋₊ = ⌊2 * |e y i| / B⌋₊ := congrFun ha i
  have g : (0 ≤ e x i) ↔ (0 ≤ e y i) := by
    have g' : decide (0 ≤ e x i) = decide (0 ≤ e y i) := congrFun hs i
    simpa using g'
  have lo (u : ℝ) : (⌊2 * |u| / B⌋₊ : ℝ) * B ≤ 2 * |u| :=
    (le_div_iff₀ hB).mp (Nat.floor_le (by positivity))
  have hi (u : ℝ) : 2 * |u| < ((⌊2 * |u| / B⌋₊ : ℝ) + 1) * B :=
    (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one _)
  have p := lo (e x i)
  have q := hi (e x i)
  rw [h] at p q
  have m := lo (e y i)
  have n := hi (e y i)
  rw [abs_lt]
  by_cases hh : 0 ≤ e x i
  · rw [abs_of_nonneg hh] at p q
    rw [abs_of_nonneg (g.mp hh)] at p q m n
    constructor <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hh)] at p q
    rw [abs_of_neg (lt_of_not_ge (mt g.mpr hh))] at p q m n
    constructor <;> linarith

end Nightfall.GLN.Price.Cuts
end

/-! ## Cube -/
/-! A stronger quotient bound using the ambient box. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι J : Type} [Fintype ι] [Fintype J] {B : ℝ} {K : Set (ι → ℝ)}

/-- The body is a central section of its coordinate box. -/
def IsSlice (K : Set (ι → ℝ)) (B : ℝ) : Prop :=
  ∀ x, x ∈ K ↔ x ∈ Submodule.span ℝ K ∧ ∀ i, |x i| ≤ B

omit [Fintype ι] in
theorem intSpan_le_span (K : Set (ι → ℝ)) : intSpan K ≤ Submodule.span ℝ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,h,rfl⟩
  exact Submodule.subset_span h

omit [Fintype ι] in
theorem IsSlice.zero (hk : IsSlice K B) (hb : 0 ≤ B) : (0 : ι → ℝ) ∈ K :=
  (hk _).mpr ⟨Submodule.zero_mem _,fun i => by simp [hb]⟩

omit [Fintype ι] in
theorem IsSlice.neg (hk : IsSlice K B) {x : ι → ℝ} (hx : x ∈ K) : -x ∈ K := by
  obtain ⟨h,g⟩ := (hk _).mp hx
  exact (hk _).mpr ⟨Submodule.neg_mem _ h,fun i => by simpa using g i⟩

omit [Fintype ι] in
theorem IsSlice.convex (hk : IsSlice K B) : Convex ℝ K := by
  intro x hx y hy a b ha hb he
  obtain ⟨hx',h⟩ := (hk _).mp hx
  obtain ⟨hy',g⟩ := (hk _).mp hy
  apply (hk _).mpr
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ a hx') (Submodule.smul_mem _ b hy'),?_⟩
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h i) ha)
    (mul_le_mul_of_nonneg_left (g i) hb)).trans (by rw [← add_mul,he,one_mul])

theorem box_approx (hB : 0 < B) (v : J → ι → ℝ) (hv : ∀ j i, |v j i| ≤ B)
    (a : J → ℝ) :
    ∃ (q : ℕ) (b : J → ℤ), 0 < q ∧ q ≤ capacity (Fintype.card ι) (Fintype.card J) ∧
      ∀ i, |∑ j, ((q:ℝ) * a j - (b j:ℝ)) * v j i| < B/2 := by
  let N := capacity (Fintype.card ι) (Fintype.card J)
  choose b hb using fun j : Fin (N+1) =>
    round_energy (fun t => (j.val:ℝ)*a t) v B hv
  let e (j : Fin (N+1)) := fun i => ∑ t, ((j.val:ℝ) * a t - (b j t:ℝ)) * v t i
  obtain ⟨u,w,hne,he⟩ := energy_collision e hB hb (by simp [N])
  obtain ⟨s,t,hst,h⟩ : ∃ s t : Fin (N+1), t < s ∧ ∀ i, |e s i - e t i| < B/2 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨w,u,h,fun i => by rw [abs_sub_comm]; exact he i⟩
    exact ⟨u,w,h,he⟩
  refine ⟨s.val - t.val,b s - b t,Nat.sub_pos_of_lt hst,
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ s.isLt),?_⟩
  intro i
  have eq : ∑ j, (((s.val - t.val : ℕ):ℝ) * a j - ((b s - b t) j:ℝ)) * v j i =
      e s i - e t i := by
    unfold e
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_sub (Nat.le_of_lt (show t.val < s.val from hst)), Pi.sub_apply, Int.cast_sub]
    ring
  rw [eq]
  exact h i

theorem box_squeeze_aux (hB : 0 < B) (hk : IsSlice K B)
    (v : J → ι → ℤ) (hv : ∀ i, integral ℝ (v i) ∈ K)
    {x : ι → ℝ} {z : ι → ℤ}
    (hx : (2 * (capacity (Fintype.card ι) (Fintype.card J) : ℝ)) • x ∈ K)
    (hV : x - integral ℝ z ∈ Submodule.span ℝ (Set.range (integral ℝ ∘ v))) :
    integral ℝ z ∈ intSpan K := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hV
  simp only [Function.comp_apply] at ha
  obtain ⟨q,b,hq,hcap,hb⟩ := box_approx hB (fun i => integral ℝ (v i))
    (fun i => ((hk _).mp (hv i)).2) a
  let N := capacity (Fintype.card ι) (Fintype.card J)
  let d : ι → ℤ := fun i => (q:ℤ) * z i + ∑ j, b j * v j i
  have hsum (c : J → ℝ) : (∑ j, c j • integral ℝ (v j)) ∈ intSpan K :=
    Submodule.sum_mem _ fun i _ => (intSpan K).smul_mem _
      (Submodule.subset_span ⟨v i,hv i,rfl⟩)
  have hvz : x - integral ℝ z ∈ intSpan K := ha ▸ hsum a
  have ha' : integral ℝ d = (q:ℝ) • integral ℝ z + ∑ j, (b j:ℝ) • integral ℝ (v j) := by
    ext i
    simp [integral,d,Finset.sum_apply]
  have hxx := (hk _).mp hx
  have hpos : (0:ℝ) < 2 * (N:ℝ) := by unfold N capacity; positivity
  have hx' := ((Submodule.span ℝ K).smul_mem_iff hpos.ne').mp hxx.1
  have hz : integral ℝ z ∈ Submodule.span ℝ K := by
    simpa using (Submodule.span ℝ K).sub_mem hx' (intSpan_le_span K hvz)
  have hd : integral ℝ d ∈ K := by
    apply (hk _).mpr
    refine ⟨?_,?_⟩
    · rw [ha']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (intSpan_le_span K (hsum _))
    intro i
    have hf : (q:ℝ) * x i - integral ℝ d i =
        ∑ j, ((q:ℝ) * a j - (b j:ℝ)) * integral ℝ (v j) i := by
      have e := congrFun ha i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at e
      rw [ha']
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sub_mul,
        Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,e]
      ring
    have hn := hxx.2 i
    change |2 * (N:ℝ) * x i| ≤ B at hn
    rw [abs_mul,abs_of_pos hpos] at hn
    have hq' : (q:ℝ) ≤ N := by exact_mod_cast hcap
    have h1 : |(q:ℝ) * x i| ≤ B / 2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ))]
      linarith [mul_le_mul_of_nonneg_right hq' (abs_nonneg (x i))]
    have h2 := hb i
    rw [← hf] at h2
    exact (abs_le.mpr (by rw [abs_le] at h1; rw [abs_lt] at h2; constructor <;> linarith))
  have hi : integral ℝ d ∈ intSpan K := Submodule.subset_span ⟨d,hd,rfl⟩
  rw [ha'] at hi
  exact ((intSpan K).smul_mem_iff (by positivity : (q:ℝ) ≠ 0)).mp
    (by simpa using (intSpan K).sub_mem hi (hsum fun j => (b j:ℝ)))

theorem box_squeeze (hB : 0 < B) (hk : IsSlice K B)
    {x : ι → ℝ} {z : ι → ℤ}
    (hx : (2 * (capacity (Fintype.card ι) (Module.finrank ℝ (intSpan K)) : ℝ)) • x ∈ K)
    (hV : x - integral ℝ z ∈ intSpan K) : integral ℝ z ∈ intSpan K := by
  obtain ⟨I,hI,v,hc,hv,hs⟩ := intSpan_basis K
  refine box_squeeze_aux (x := x) hB hk v hv ?_ ?_
  · rw [hc]; exact hx
  · rw [hs]; exact hV

end Nightfall.GLN.Price.Cuts
end

/-! ## EmptyWidth -/
/-! A conditional reduction from a geometric empty-body width bound to
a derivation-depth budget. The geometric input only mentions convex sets,
their integral points, and ranges of integer linear forms. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type}

/-- Direction space of the affine hull, also defined for empty sets. -/
def diffSpan (K : Set (ι → ℝ)) :=
  Submodule.span ℝ {v | ∃ x ∈ K, ∃ y ∈ K, x - y = v}

def diffDim (K : Set (ι → ℝ)) := Module.finrank ℝ (diffSpan K)

variable [Fintype ι] {K J : Set (ι → ℝ)} {f : ι → ℤ} {S : Rules ι}

/-- Open unit slab avoiding every integral level of some integral form. -/
def BetweenLevels (K : Set (ι → ℝ)) : Prop :=
  ∃ (f : ι → ℤ) (b : ℤ), ∀ x ∈ K, (b : ℝ) < evalK f x ∧ evalK f x < (b : ℝ) + 1

/-- Nonconstant integer form of strict width below twice the affine dimension. -/
def NarrowForm (K : Set (ι → ℝ)) : Prop :=
  ∃ f : ι → ℤ, (∃ x ∈ K, ∃ y ∈ K, evalK f x ≠ evalK f y) ∧
    ∀ x ∈ K, ∀ y ∈ K, evalK f x - evalK f y < 2 * (diffDim K : ℝ)

/-- Geometric hypothesis only. Width is required for positive-dimensional,
compact, convex, integer-free sets outside the trivial slab case. -/
def EmptyFlat (ι : Type) [Fintype ι] : Prop :=
  ∀ K : Set (ι → ℝ), K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ l : ι → ℤ, integral ℝ l ∉ K) → 0 < diffDim K →
    BetweenLevels K ∨ NarrowForm K

theorem diffDim_le (K : Set (ι → ℝ)) : diffDim K ≤ Fintype.card ι := by
  rw [← Module.finrank_fintype_fun_eq_card (R := ℝ) (η := ι)]
  exact Submodule.finrank_le _

omit [Fintype ι] in
theorem diffSpan_mono (h : J ⊆ K) : diffSpan J ≤ diffSpan K := by
  apply Submodule.span_mono
  rintro v ⟨x,hx,y,hy,he⟩
  exact ⟨x,h hx,y,h hy,he⟩

theorem diffDim_mono (h : J ⊆ K) : diffDim J ≤ diffDim K :=
  Submodule.finrank_mono (diffSpan_mono h)

private theorem ew_eval_sub (f : ι → ℤ) (x y : ι → ℝ) :
    evalK f (x-y) = evalK f x - evalK f y := by
  simp [evalK,mul_sub,Finset.sum_sub_distrib]

theorem diffSpan_killed {t : ℝ} (ht : ∀ x ∈ J, evalK f x = t)
    {z : ι → ℝ} (hz : z ∈ diffSpan J) : evalK f z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    rw [ew_eval_sub,ht x hx,ht y hy,sub_self]
  | zero => simp [evalK]
  | add x y _ _ hx hy =>
    simp only [evalK,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
    rw [hx,hy,add_zero]
  | smul a x _ hx =>
    simp only [evalK,Pi.smul_apply,smul_eq_mul,mul_left_comm (f _ : ℝ) a,
      ← Finset.mul_sum] at *
    rw [hx,mul_zero]

theorem diffDim_drop {t : ℝ} (h : J ⊆ K) (ht : ∀ x ∈ J, evalK f x = t)
    (hn : ∃ x ∈ K, ∃ y ∈ K, evalK f x ≠ evalK f y) :
    diffDim J < diffDim K := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (diffSpan_mono h) ?_
  intro hle
  obtain ⟨x,hx,y,hy,hne⟩ := hn
  have hs : x-y ∈ diffSpan K := Submodule.subset_span ⟨x,hx,y,hy,rfl⟩
  have he := diffSpan_killed ht (hle hs)
  rw [ew_eval_sub] at he
  exact hne (sub_eq_zero.mp he)

private theorem ew_eval_neg (f : ι → ℤ) (x : ι → ℝ) :
    evalK (-f) x = -evalK f x := by simp [evalK,Finset.sum_neg_distrib]

theorem face_real_subset (S : Rules ι) (f : ι → ℤ) (u : ℤ) :
    realFeasible (face S f u) ⊆ realFeasible S :=
  fun _ hx g v h => hx g v (.inl (.inl h))

theorem face_real_eq (S : Rules ι) (f : ι → ℤ) (u : ℤ) :
    ∀ x ∈ realFeasible (face S f u), evalK f x = (u : ℝ) := by
  intro x hx
  have hn := hx (-f) (-u) (.inr ⟨rfl,rfl⟩)
  rw [ew_eval_neg,Int.cast_neg] at hn
  exact le_antisymm (hx f u (.inl (.inr ⟨rfl,rfl⟩))) (neg_le_neg_iff.mp hn)

theorem face_diffDim_lt {u : ℤ}
    (hn : ∃ x ∈ realFeasible S, ∃ y ∈ realFeasible S, evalK f x ≠ evalK f y) :
    diffDim (realFeasible (face S f u)) < diffDim (realFeasible S) :=
  diffDim_drop (face_real_subset S f u) (face_real_eq S f u) hn

theorem valid_iff_integral_real (S : Rules ι) (l : ι → ℤ) :
    Valid S l ↔ integral ℝ l ∈ realFeasible S := by
  have he (f : ι → ℤ) : evalK f (integral ℝ l) = (pairZ l f : ℝ) := by
    simp [evalK,integral,pairZ,mul_comm]
  simp only [realFeasible,Set.mem_ofPred_eq,Valid,he,Int.cast_le]

theorem realFeasible_convex (S : Rules ι) : Convex ℝ (realFeasible S) := by
  intro x hx y hy a b ha hb hab f t hf
  have he : evalK f (a • x + b • y) = a * evalK f x + b * evalK f y := by
    simp only [evalK,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (f _ : ℝ) a,mul_left_comm (f _ : ℝ) b]
  rw [he]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx f t hf) ha)
    (mul_le_mul_of_nonneg_left (hy f t hf) hb)
  simpa only [← add_mul,hab,one_mul] using h

theorem DerAt.no_cut_real {b : ℤ} {n : ℕ} (h : DerAt S n f b)
    (hn : n = 0) {x : ι → ℝ} (hx : x ∈ realFeasible S) : evalK f x ≤ (b : ℝ) := by
  induction h with
  | hyp h => exact hx _ _ h
  | zero => simp [evalK]
  | @add _ f g b c _ _ ih jh =>
    have he : evalK (f+g) x = evalK f x + evalK g x := by
      simp [evalK,add_mul,Finset.sum_add_distrib]
    rw [he,Int.cast_add]
    exact add_le_add (ih hn) (jh hn)
  | @scale _ f b d hd _ ih =>
    have he : evalK (d • f) x = (d : ℝ) * evalK f x := by
      simp [evalK,Finset.mul_sum,mul_assoc]
    rw [he,Int.cast_mul]
    exact mul_le_mul_of_nonneg_left (ih hn) (by exact_mod_cast hd)
  | weak _ h ih => exact (ih hn).trans (Int.cast_le.mpr h)
  | cut => contradiction

theorem evalK_continuous (f : ι → ℤ) : Continuous (fun x : ι → ℝ => evalK f x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem realFeasible_closed (S : Rules ι) : IsClosed (realFeasible S) := by
  have he : realFeasible S = ⋂ (f : ι → ℤ) (b : ℤ) (_ : S f b),
      {x : ι → ℝ | evalK f x ≤ (b : ℝ)} := by
    ext x
    simp only [realFeasible,Set.mem_ofPred_eq,Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (evalK_continuous f) continuous_const

variable [DecidableEq ι] {lo hi : ι → ℤ}

theorem realFeasible_compact (hb : BoxAt S 0 lo hi) : IsCompact (realFeasible S) := by
  refine (isCompact_Icc (a := integral ℝ lo) (b := integral ℝ hi)).of_isClosed_subset
    (realFeasible_closed _) ?_
  intro x hx
  constructor
  · intro i
    have hl := (hb i).2.no_cut_real rfl hx
    simpa [evalK,integral,unitV] using hl
  · intro i
    have hu := (hb i).1.no_cut_real rfl hx
    simpa [evalK,integral,unitV] using hu

/-- At affine dimension zero a nonintegral coordinate gives a slab. -/
theorem betweenLevels_zero (hne : K.Nonempty) (hem : ∀ l : ι → ℤ, integral ℝ l ∉ K)
    (hz : diffDim K = 0) : BetweenLevels K := by
  obtain ⟨x,hx⟩ := hne
  have hn : ∃ i, (⌊x i⌋ : ℝ) < x i := by
    by_contra! hn
    have he : integral ℝ (fun i => ⌊x i⌋) = x := by
      funext i
      exact le_antisymm (Int.floor_le (x i)) (hn i)
    exact hem _ (he.symm ▸ hx)
  obtain ⟨i,hi⟩ := hn
  refine ⟨unitV i,⌊x i⌋,?_⟩
  intro y hy
  have hsub : y-x ∈ diffSpan K := Submodule.subset_span ⟨y,hy,x,hx,rfl⟩
  rw [show diffSpan K = ⊥ from Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at hsub
  rw [sub_eq_zero.mp hsub]
  simpa [evalK,unitV] using And.intro hi (Int.lt_floor_add_one (x i))

theorem betweenLevels_refute (hb : BoxAt S 0 lo hi) (hs : BetweenLevels (realFeasible S)) :
    DerAt S 1 0 (-1) := by
  obtain ⟨f,b,h⟩ := hs
  have hp : DerAt S 1 f b := real_cut hb (fun x hx => (h x hx).2)
  have hn : DerAt S 1 (-f) (-(b+1)) := by
    apply real_cut hb
    intro x hx
    rw [ew_eval_neg,Int.cast_neg,Int.cast_add, Int.cast_one]
    linarith only [(h x hx).1]
  have hh := hp.add hn
  rw [add_neg_cancel,show b + -(b+1) = -1 by omega] at hh
  exact hh


/-- Convert a strict geometric width into a pair of integral first-round
bounds with at most 2d integer levels. -/
theorem narrowForm_round (hb : BoxAt S 0 lo hi) (hne : (realFeasible S).Nonempty)
    (hs : NarrowForm (realFeasible S)) :
    ∃ (f : ι → ℤ) (a b : ℤ),
      (∃ x ∈ realFeasible S, ∃ y ∈ realFeasible S, evalK f x ≠ evalK f y) ∧
      DerAt S 1 f b ∧ DerAt S 1 (-f) (-a) ∧
      (b-a).toNat ≤ 2 * diffDim (realFeasible S) - 1 := by
  obtain ⟨f,hn,hw⟩ := hs
  have hc := realFeasible_compact hb
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hne (evalK_continuous f).continuousOn
  obtain ⟨q,hq,hℓ⟩ := hc.exists_isMinOn hne (evalK_continuous f).continuousOn
  refine ⟨f,⌈evalK f q⌉,⌊evalK f p⌋,hn,?_,?_,?_⟩
  · exact real_cut hb fun x hx => (hm hx).trans_lt (Int.lt_floor_add_one _)
  · apply real_cut hb
    intro x hx
    rw [ew_eval_neg,Int.cast_neg]
    have h : evalK f q ≤ evalK f x := hℓ hx
    linarith only [h, Int.ceil_lt_add_one (evalK f q)]
  · have h : (⌊evalK f p⌋ : ℝ) - (⌈evalK f q⌉ : ℝ) < 2 * (diffDim (realFeasible S) : ℝ) :=
      (sub_le_sub (Int.floor_le _) (Int.le_ceil _)).trans_lt (hw p hp q hq)
    have he : ⌊evalK f p⌋ - ⌈evalK f q⌉ < 2 * (diffDim (realFeasible S) : ℤ) := by
      exact_mod_cast h
    omega

/-- Recursive width certificates from the stated geometric assumption.
Only a nonconstant form is used to decrease affine dimension. -/
theorem widthTree_of_flatness (geo : EmptyFlat ι) (hb : BoxAt S 0 lo hi)
    (hem : ∀ l, ¬ Valid S l) {m : ℕ} (hd : diffDim (realFeasible S) ≤ m) :
    WidthTree (fun i => 2*i-1) m S := by
  induction m using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hne : (realFeasible S).Nonempty
    · have hni : ∀ l : ι → ℤ, integral ℝ l ∉ realFeasible S :=
        fun l h => hem l ((valid_iff_integral_real S l).mpr h)
      by_cases hz : diffDim (realFeasible S) = 0
      · exact .leaf (betweenLevels_refute hb (betweenLevels_zero hne hni hz))
      have hpos : 0 < diffDim (realFeasible S) := Nat.pos_of_ne_zero hz
      rcases geo _ hne (realFeasible_compact hb) (realFeasible_convex S) hni hpos with hs|hs
      · exact .leaf (betweenLevels_refute hb hs)
      obtain ⟨f,a,b,hn,hp,hm,hw⟩ := narrowForm_round hb hne hs
      cases m with
      | zero => omega
      | succ m =>
        refine .node hp hm (by omega) ?_
        intro u _ _
        have hbox : BoxAt (face S f u) 0 lo hi :=
          fun i => ⟨(hb i).1.on_face _ _,(hb i).2.on_face _ _⟩
        have hdrop := face_diffDim_lt (u := u) hn
        exact ih m (by omega) hbox
          (fun l hl => hem l (fun g c h => hl g c (.inl (.inl h)))) (by omega)
    · exact .leaf ((real_refute hb (fun x hx => hne ⟨x,hx⟩)).mono (by decide))

theorem refute_factorial (geo : EmptyFlat ι) (hb : BoxAt S 0 lo hi)
    (hem : ∀ l, ¬ Valid S l) {m : ℕ} (hd : diffDim (realFeasible S) ≤ m) :
    DerAt S (6 * Nat.factorial m - 1) 0 (-1) := by
  have hh := flatDepth_factorial (W := fun i => 2*i-1) (d := m) (fun _ _ _ => le_rfl)
  exact (widthTree_of_flatness geo hb hem hd).refute.mono (by omega)

end Nightfall.GLN.Price.Cuts
end

/-! ## FactorialCut -/
namespace Nightfall.GLN.Price.Cuts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lo hi f : ι → ℤ} {S : Rules ι}

/-- A form annihilating the integer tests, with initial real upper bound
strictly below k+1, vanishes after at most k face removals. Each nonempty
positive level reduces the affine dimension by one. -/
theorem tighten_factorial (geo : EmptyFlat ι) (hb : BoxAt S 0 lo hi)
    (hz : (0 : ι → ℝ) ∈ realFeasible S)
    {m k : ℕ} (hd : diffDim (realFeasible S) ≤ m)
    (hv : ∀ l, Valid S l → pairZ l f = 0)
    (hu : ∀ x ∈ realFeasible S, evalK f x < (k : ℝ) + 1) :
    DerAt S (1 + k * (6 * Nat.factorial (m-1))) f 0 := by
  have hu' : DerAt S 1 f (k : ℤ) := real_cut hb fun x hx => by simpa using hu x hx
  have hfe : ∀ u : ℤ, 0 < u → u ≤ ↑k →
      DerAt (face S f u) (flatDepth (fun i => 2*i-1) (m-1)) 0 (-1) := by
    intro u hp _
    have hbox : BoxAt (face S f u) 0 lo hi :=
      fun i => ⟨(hb i).1.on_face _ _,(hb i).2.on_face _ _⟩
    by_cases hn : (realFeasible (face S f u)).Nonempty
    · obtain ⟨x,hx⟩ := hn
      have hneq : evalK f x ≠ evalK f (0 : ι → ℝ) := by
        rw [face_real_eq S f u x hx]
        simpa [evalK] using hp.ne'
      have hdrop := face_diffDim_lt (S := S) (u := u) (f := f)
        ⟨x,face_real_subset S f u hx,0,hz,hneq⟩
      apply WidthTree.refute
      refine widthTree_of_flatness geo hbox ?_ (by omega)
      intro l hl
      have he := hv l (fun g b hg => hl g b (.inl (.inl hg)))
      have hl' := hl (-f) (-u) (.inr ⟨rfl,rfl⟩)
      rw [dot_neg] at hl'
      omega
    · exact (real_refute hbox (fun x hx => hn ⟨x,hx⟩)).mono (Nat.zero_le _)
  apply (hu'.tighten_le hfe (show ((k : ℤ) - 0).toNat ≤ k by omega)).mono
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (flatDepth_factorial
    (fun _ _ _ => le_rfl))) _

end Nightfall.GLN.Price.Cuts

/-! ## Translated -/
/-! Translate a shrunken copy of a symmetric body away from the survivor
space, then thicken along that space without introducing integer points. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {B : ℝ}
  {f : ι → ℤ} {y : ι → ℝ} {k : ℕ}

theorem ev_add (f : ι → ℤ) (x y : ι → ℝ) :
    evalK f (x+y) = evalK f x + evalK f y := by
  simp [evalK,mul_add,Finset.sum_add_distrib]

theorem ev_smul (f : ι → ℤ) (a : ℝ) (x : ι → ℝ) :
    evalK f (a • x) = a * evalK f x := by
  simp only [evalK,Pi.smul_apply,smul_eq_mul,mul_left_comm (f _ : ℝ) a,Finset.mul_sum]

theorem ev_minus (f : ι → ℤ) (x : ι → ℝ) :
    evalK f (-x) = -evalK f x := by simp [evalK,Finset.sum_neg_distrib]

theorem minus_ev (f : ι → ℤ) (x : ι → ℝ) :
    evalK (-f) x = -evalK f x := by simp [evalK,Finset.sum_neg_distrib]

theorem ev_zero (f : ι → ℤ) : evalK f (0 : ι → ℝ) = 0 := by simp [evalK]
theorem ev_int (f z : ι → ℤ) :
    evalK f (integral ℝ z) = (pairZ z f : ℝ) := by simp [evalK,integral,pairZ,mul_comm]

theorem ev_span {A : Set (ι → ℝ)} (h : ∀ x ∈ A, evalK f x = 0)
    {v : ι → ℝ} (hv : v ∈ Submodule.span ℝ A) : evalK f v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ev_zero f
  | add x y _ _ hx hy => rw [ev_add,hx,hy,add_zero]
  | smul a x _ hx => rw [ev_smul,hx,mul_zero]

theorem ev_intSpan (h : ∀ z : ι → ℤ, integral ℝ z ∈ K → pairZ z f = 0)
    {v : ι → ℝ} (hv : v ∈ intSpan K) : evalK f v = 0 := by
  refine ev_span (A := integral ℝ '' {w | integral ℝ w ∈ K}) ?_ hv
  rintro _ ⟨z,hz,rfl⟩
  rw [ev_int,h z hz,Int.cast_zero]

def Excludes (K : Set (ι → ℝ)) (k : ℕ) : Prop :=
  ∀ (x : ι → ℝ) (z : ι → ℤ), (k : ℝ) • x ∈ K →
    x - integral ℝ z ∈ intSpan K → integral ℝ z ∈ intSpan K

def thick (ι : Type) [Fintype ι] : ℝ := 2 * ((Fintype.card ι : ℝ) + 1)

def shift (k : ℕ) (y x v : ι → ℝ) :=
  (3 * (k:ℝ))⁻¹ • (x + (2:ℝ) • y) + thick ι • v

def translated (K : Set (ι → ℝ)) (k : ℕ) (y : ι → ℝ) : Set (ι → ℝ) :=
  (fun p : (ι → ℝ) × (ι → ℝ) => shift k y p.1 p.2) ''
    (K ×ˢ (K ∩ (intSpan K : Set (ι → ℝ))))

theorem shift_mem {x v : ι → ℝ} (hx : x ∈ K) (hv : v ∈ K) (hi : v ∈ intSpan K) :
    shift k y x v ∈ translated K k y := ⟨(x,v),⟨hx,hv,hi⟩,rfl⟩

theorem shift_eval (k : ℕ) (y x v : ι → ℝ) (f : ι → ℤ) :
    evalK f (shift k y x v) = (3*(k:ℝ))⁻¹ * (evalK f x + 2 * evalK f y) +
      thick ι * evalK f v := by simp only [shift,ev_add,ev_smul]

theorem translated_compact (hc : IsCompact K) : IsCompact (translated K k y) := by
  have hc' := hc.inter_right (intSpan K).isClosed_of_finiteDimensional
  exact (hc.prod hc').image (by unfold shift; fun_prop)

theorem translated_convex (hc : Convex ℝ K) : Convex ℝ (translated K k y) := by
  rintro _ ⟨⟨x,v⟩,⟨hx,hv,hi⟩,rfl⟩ _ ⟨⟨x',v'⟩,⟨hx',hv',hi'⟩,rfl⟩ a b ha hb he
  have hm := shift_mem (k := k) (y := y) (hc hx hx' ha hb he) (hc hv hv' ha hb he)
    ((intSpan K).add_mem ((intSpan K).smul_mem a hi) ((intSpan K).smul_mem b hi'))
  convert hm using 1
  ext i
  simp only [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination 2 * (3 * (k:ℝ))⁻¹ * y i * he

theorem translated_empty (H : Excludes K k) (hK : IsSlice K B)
    (hk : 0 < k) (hy : y ∈ K) (hpos : 0 < evalK f y)
    (hm : ∀ x ∈ K, evalK f x ≤ evalK f y) (hz : ∀ z : ι → ℤ, integral ℝ z ∈ K → pairZ z f = 0) :
    ∀ z : ι → ℤ, integral ℝ z ∉ translated K k y := by
  rintro z ⟨⟨x,v⟩,⟨hx,_,hi⟩,he⟩
  let u := (3*(k:ℝ))⁻¹ • (x + (2:ℝ) • y)
  change u + thick ι • v = integral ℝ z at he
  have hu : (k:ℝ) • u ∈ K := by
    have heq : (k:ℝ) • u = (1/3:ℝ) • x + (2/3:ℝ) • y := by
      ext i
      simp only [u,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      have hne : (k:ℝ) ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact hK.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have hv : u - integral ℝ z ∈ intSpan K := by
    rw [← he,sub_add_cancel_left]
    exact (intSpan K).neg_mem ((intSpan K).smul_mem _ hi)
  have h0 := ev_intSpan hz ((intSpan K).add_mem (H u z hu hv) ((intSpan K).neg_mem
    ((intSpan K).smul_mem (thick ι) hi)))
  rw [← he,add_neg_cancel_right] at h0
  unfold u at h0
  rw [ev_smul,ev_add,ev_smul] at h0
  have hneg := hm (-x) (hK.neg hx)
  rw [ev_minus] at hneg
  exact (mul_pos (by positivity : (0:ℝ) < (3*(k:ℝ))⁻¹) (by linarith :
    0 < evalK f x + 2 * evalK f y)).ne' h0

end Nightfall.GLN.Price.Cuts
end

/-! ## Thin -/
/-! A single geometric input supplies thin directions in every nontrivial slice. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {B : ℝ}
  {M : ι → ℤ} {y : ι → ℝ} {k : ℕ}

theorem form_of_empty (geo : EmptyFlat ι) {A : Set (ι → ℝ)}
    (hn : A.Nonempty) (hc : IsCompact A) (hv : Convex ℝ A)
    (he : ∀ z : ι → ℤ, integral ℝ z ∉ A)
    (ha : A ⊆ Submodule.span ℝ K) :
    ∃ f : ι → ℤ, (∃ x ∈ K, evalK f x ≠ 0) ∧
        ∀ x ∈ A, ∀ y ∈ A, evalK f x - evalK f y < thick ι := by
  classical
  have split : BetweenLevels A ∨ NarrowForm A := by
    by_cases hd : diffDim A = 0
    · exact Or.inl (betweenLevels_zero hn he hd)
    exact geo A hn hc hv he (Nat.pos_of_ne_zero hd)
  have hp : (1:ℝ) ≤ thick ι := by unfold thick; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  rcases split with ⟨f,b,h⟩|⟨f,⟨x,hx,y,hy,hne⟩,h⟩
  · refine ⟨f,?_,?_⟩
    · by_contra! hz
      obtain ⟨x,hx⟩ := hn
      have ha' := h x hx
      rw [ev_span hz (ha hx)] at ha'
      have e₁ : b < 0 := by exact_mod_cast ha'.1
      have e₂ : 0 < b + 1 := by exact_mod_cast ha'.2
      omega
    · intro x hx y hy
      linarith [(h x hx).2,(h y hy).1]
  · refine ⟨f,?_,?_⟩
    · by_contra! hz
      exact hne ((ev_span hz (ha hx)).trans (ev_span hz (ha hy)).symm)
    · intro u hu v hw
      apply (h u hu v hw).trans
      unfold thick
      have hh : (diffDim A : ℝ) ≤ Fintype.card ι := by exact_mod_cast diffDim_le A
      linarith

def layerCount (d k : ℕ) := 3 * k * (d + 1)

theorem thin_slice (geo : EmptyFlat ι) (hc : IsCompact K) (hK : IsSlice K B) (hB : 0 < B)
    (hk : 0 < k) (hE : Excludes K k)
    (hz : ∀ z : ι → ℤ, integral ℝ z ∈ K → pairZ z M = 0)
    (hn : ∃ x ∈ K, evalK M x ≠ 0) :
    ∃ f : ι → ℤ, (∃ x ∈ K, evalK f x ≠ 0) ∧
      (∀ z : ι → ℤ, integral ℝ z ∈ K → pairZ z f = 0) ∧
      ∀ x ∈ K, |evalK f x| < (layerCount (Fintype.card ι) k : ℝ) := by
  have h0 := hK.zero hB.le
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨_,h0⟩ (evalK_continuous M).continuousOn
  have hpos : 0 < evalK M y := by
    obtain ⟨x,hx,hnx⟩ := hn
    have h1 : evalK M x ≤ evalK M y := hm hx
    have h2 : evalK M (-x) ≤ evalK M y := hm (hK.neg hx)
    rw [ev_minus] at h2
    rcases lt_or_gt_of_ne hnx with h|h <;> linarith
  have hem := translated_empty hE hK hk hy hpos (fun _ hx => hm hx) hz
  have ha : translated K k y ⊆ Submodule.span ℝ K := by
    rintro _ ⟨⟨x,v⟩,⟨hx,hv,_⟩,rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.subset_span hx) (Submodule.smul_mem _ _ (Submodule.subset_span hy))))
      (Submodule.smul_mem _ _ (Submodule.subset_span hv))
  have hmem := shift_mem (k := k) (y := y) h0 h0 (intSpan K).zero_mem
  obtain ⟨f,hne,hw⟩ := form_of_empty geo ⟨_,hmem⟩ (translated_compact hc)
    (translated_convex hK.convex) hem ha
  have ht : 0 < thick ι := by unfold thick; positivity
  refine ⟨f,hne,?_,?_⟩
  · intro z hz'
    have hz'' := shift_mem (k := k) (y := y) h0 hz'
      (show integral ℝ z ∈ intSpan K from Submodule.subset_span ⟨z,hz',rfl⟩)
    have h1 := hw _ hz'' _ hmem
    have h2 := hw _ hmem _ hz''
    rw [shift_eval,shift_eval,ev_zero,ev_int] at h1 h2
    have hp : (pairZ z f : ℝ) < 1 := by
      apply (mul_lt_mul_iff_right₀ ht).mp
      linarith
    have hm' : (-1:ℝ) < (pairZ z f : ℝ) := by
      apply (mul_lt_mul_iff_right₀ ht).mp
      linarith
    have pp : pairZ z f < 1 := by exact_mod_cast hp
    have mm : -1 < pairZ z f := by exact_mod_cast hm'
    omega
  · intro x hx
    have h1 := shift_mem (k := k) (y := y) hx h0 (intSpan K).zero_mem
    have h2 := shift_mem (k := k) (y := y) (hK.neg hx) h0 (intSpan K).zero_mem
    have hu := hw _ h1 _ h2
    have hl := hw _ h2 _ h1
    rw [shift_eval,shift_eval,ev_minus,ev_zero,mul_zero,add_zero,add_zero,← mul_sub] at hu hl
    have ha' : 0 < 3 * (k:ℝ) := by positivity
    have p := mul_lt_mul_of_pos_left hu ha'
    have q := mul_lt_mul_of_pos_left hl ha'
    rw [← mul_assoc,mul_inv_cancel₀ ha'.ne'] at p q
    unfold thick at p q
    unfold layerCount
    push_cast
    rw [abs_lt]
    constructor <;> linarith

end Nightfall.GLN.Price.Cuts
end

/-! ## SliceRank -/
/-! A dimension-only depth budget at every fixed price prefix. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι κ : Type} [Fintype ι] {S : Rules ι}
  {f M : ι → ℤ} {B : ℝ} {k m : ℕ}

theorem zero_face_mem {x : ι → ℝ} :
    x ∈ realFeasible (face S f 0) ↔ x ∈ realFeasible S ∧ evalK f x = 0 := by
  refine ⟨fun hx => ⟨face_real_subset _ _ _ hx,?_⟩,?_⟩
  · simpa using face_real_eq S f 0 x hx
  rintro ⟨hx,he⟩ g b ((h|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
  · exact hx _ _ h
  · simp [he]
  · simp [minus_ev,he]

theorem zero_face_slice (h : IsSlice (realFeasible S) B) (f : ι → ℤ) :
    IsSlice (realFeasible (face S f 0)) B := by
  intro x
  refine ⟨fun hx => ⟨Submodule.subset_span hx,
    ((h x).mp (face_real_subset _ _ _ hx)).2⟩,?_⟩
  rintro ⟨hs,hb⟩
  exact zero_face_mem.mpr ⟨(h x).mpr ⟨Submodule.span_mono (face_real_subset S f 0) hs,hb⟩,
    ev_span (fun _ hx => (zero_face_mem.mp hx).2) hs⟩

theorem zero_face_excludes (h : Excludes (realFeasible S) k)
    (hz : ∀ z : ι → ℤ, integral ℝ z ∈ realFeasible S → pairZ z f = 0) :
    Excludes (realFeasible (face S f 0)) k := by
  have he : intSpan (realFeasible (face S f 0)) = intSpan (realFeasible S) := by
    have he' : {w : ι → ℤ | integral ℝ w ∈ realFeasible (face S f 0)} =
        {w : ι → ℤ | integral ℝ w ∈ realFeasible S} := by
      ext z
      refine ⟨fun hx => face_real_subset _ _ _ hx,
        fun hx => zero_face_mem.mpr ⟨hx,?_⟩⟩
      rw [ev_int,hz z hx,Int.cast_zero]
    unfold intSpan
    rw [he']
  unfold Excludes
  rw [he]
  exact fun x z hx hv => h x z (face_real_subset _ _ _ hx) hv

def rounds (d k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (1 + layerCount d k * (6 * m.factorial)) + rounds d k m

theorem rounds_pos (d k m : ℕ) : 1 ≤ rounds d k m := by
  cases m <;> rw [rounds]; omega

theorem rounds_closed (d k m : ℕ) :
    rounds d k m = 1 + m + (layerCount d k * 6) * ∑ j ∈ Finset.range m, j.factorial := by
  induction m with
  | zero => simp [rounds]
  | succ m ih =>
    rw [rounds,ih,Finset.sum_range_succ]
    ring

variable [DecidableEq ι] {lo hi : ι → ℤ}

theorem slice_rank (geo : EmptyFlat ι) (hb : BoxAt S 0 lo hi)
    (hB : 0 < B) (hK : IsSlice (realFeasible S) B)
    (hk : 0 < k) (hE : Excludes (realFeasible S) k)
    (hd : diffDim (realFeasible S) ≤ m)
    (hv : ∀ z, Valid S z → pairZ z M = 0) :
    DerAt S (rounds (Fintype.card ι) k m) M 0 := by
  induction m using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    have h0 := hK.zero hB.le
    by_cases hn : ∃ x ∈ realFeasible S, evalK M x ≠ 0
    · obtain ⟨g,⟨x,hx,hne⟩,hz,hu⟩ := thin_slice (M := M) geo (realFeasible_compact hb)
        hK hB hk hE (fun z h => hv z ((valid_iff_integral_real S z).mpr h)) hn
      have drop := face_diffDim_lt (u := 0) (S := S) (f := g)
        ⟨x,hx,0,h0,by rw [ev_zero]; exact hne⟩
      cases m with
      | zero => omega
      | succ m =>
        have hbox : BoxAt (face S g 0) 0 lo hi :=
          fun i => ⟨(hb i).1.on_face _ _,(hb i).2.on_face _ _⟩
        have hi' := ih m (by omega) hbox (zero_face_slice hK g)
          (zero_face_excludes hE hz) (by omega) (fun z h =>
            hv z fun f b hh => h f b (.inl (.inl hh)))
        let j := layerCount (Fintype.card ι) k
        have hv' : ∀ z, Valid S z → pairZ z g = 0 :=
          fun z h => hz z ((valid_iff_integral_real S z).mp h)
        have hp := tighten_factorial (k := j) geo hb h0 hd hv' (by
          intro w hw
          exact (le_abs_self _).trans_lt ((hu w hw).trans (lt_add_one _)))
        have hm := tighten_factorial (f := -g) (k := j) geo hb h0 hd
          (fun z h => by rw [dot_neg,hv' z h,neg_zero]) (by
            intro w hw
            rw [minus_ev]
            exact (neg_le_abs _).trans_lt ((hu w hw).trans (lt_add_one _)))
        rw [rounds]
        apply hi'.bind
        rintro f b ((hs|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
        · exact .hyp hs
        · exact hp
        · rw [neg_zero]; exact hm
    · push Not at hn
      exact (real_cut hb (f := M) (b := 0) fun x hx => by rw [hn x hx]; norm_num).mono
        (rounds_pos _ _ _)

end Nightfall.GLN.Price.Cuts
end

/-! ## Persistence -/
/-! A pair of opposite real points survives repeated rounding when each
integral normal either vanishes on the ray, has a large pairing there,
or is supported by a surviving integral point. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts.Persistence

def factor (R : ℕ) : ℝ := 1 - 1 / (R : ℝ)

variable {R j n : ℕ}

theorem factor_pos (hR : 2 ≤ R) : 0 < factor R := by
  have h : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < R)).mpr h)

theorem factor_le (R : ℕ) : factor R ≤ 1 :=
  sub_le_self _ (by positivity)

private theorem next_ratio (hR : 2 ≤ R) :
    1 ≤ (1 + (R : ℝ) * (factor (R+1) / factor R - 1)) * factor (R+1) := by
  have hr : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have h1 : (0 : ℝ) < R - 1 := by linarith
  have he : (1 + (R : ℝ) * (factor (R+1) / factor R - 1)) * factor (R+1) =
      1 + 1 / (((R : ℝ) - 1) * (R + 1)^2) := by
    have ha : (0 : ℝ) < R := by linarith
    have hb : (0 : ℝ) < R + 1 := by linarith
    have hc : factor R = ((R : ℝ) - 1) / R := by unfold factor; field_simp
    have hd : factor (R+1) = (R : ℝ) / (R + 1) := by
      unfold factor
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    rw [hd,hc]
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem factor_pow_mono (hR : 2 ≤ R) :
    factor R ^ R ≤ factor (R+1) ^ (R+1) := by
  have ha := factor_pos hR
  have hb : 0 < factor (R+1) := factor_pos (by omega)
  have hc : (-1 : ℝ) ≤ factor (R+1) / factor R :=
    (by linarith : (-1 : ℝ) ≤ 0).trans (div_pos hb ha).le
  have hd := (next_ratio hR).trans (mul_le_mul_of_nonneg_right
    (one_add_mul_sub_le_pow hc R) hb.le)
  rw [div_pow,div_mul_eq_mul_div,← pow_succ] at hd
  simpa using (le_div_iff₀ (pow_pos ha _)).mp hd

theorem block_fraction (hR : 2 ≤ R) : (1 : ℝ) / 4 ≤ factor R ^ R := by
  induction R, hR using Nat.le_induction with
  | base => norm_num [factor]
  | succ k hk ih => exact ih.trans (factor_pow_mono hk)

theorem many_blocks (hR : 2 ≤ R) (r : ℕ) :
    (1 : ℝ) / (2 ^ r) ≤ factor R ^ (R * (r / 2)) := by
  rw [pow_mul]
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) (block_fraction hR) (r/2)
  apply le_trans _ ha
  rw [div_pow,one_pow,show (4 : ℝ) = 2 ^ 2 by norm_num,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))

/-- A single contraction compensates for one integer rounding. -/
theorem contract (hR : 2 ≤ R) {v : ℝ} {b : ℤ} (hv : v < (b : ℝ) + 1)
    (h : v = 0 ∨ (R : ℝ) ≤ v ∨ (R : ℝ) ≤ b) :
    factor R * v ≤ (b : ℝ) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  by_cases hbig : (R : ℝ) ≤ v
  · have ht : 1 ≤ v / R := (one_le_div hr).mpr hbig
    rw [factor,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith
  rcases h with h0|hbad|hb
  · rw [h0,mul_zero]
    have hb : (0 : ℤ) < b + 1 := by rw [h0] at hv; exact_mod_cast hv
    exact_mod_cast (show (0 : ℤ) ≤ b by omega)
  · exact False.elim (hbig hbad)
  · have hp : factor R * v ≤ factor R * R :=
      mul_le_mul_of_nonneg_left (le_of_not_ge hbig) (factor_pos hR).le
    exact hp.trans ((mul_le_of_le_one_left hr.le (factor_le _)).trans hb)

variable {ι : Type} [Fintype ι] {S : Rules ι} {x : ι → ℝ} {η : ℝ}
  {f : ι → ℤ} {b : ℤ}

/-- η may be any lower bound for the retained fraction at the final stage.
The integral alternative is signed, so only a positive support witness is needed. -/
def CriticalGap (S : Rules ι) (x : ι → ℝ) (R : ℕ) (η : ℝ) : Prop :=
  ∀ f, evalK f x = 0 ∨ (R : ℝ) ≤ η * |evalK f x| ∨
    ∃ z, Valid S z ∧ (R : ℤ) ≤ pairZ z f

private theorem eval_zsmul (d : ℤ) (f : ι → ℤ) (x : ι → ℝ) :
    evalK (d • f) x = (d : ℝ) * evalK f x := by
  simp [evalK,Finset.mul_sum,mul_assoc]

private theorem eval_sum (f g : ι → ℤ) (x : ι → ℝ) :
    evalK (f + g) x = evalK f x + evalK g x := by
  simp [evalK,add_mul,Finset.sum_add_distrib]

theorem retained_bound (hR : 2 ≤ R) (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    (hg : CriticalGap S x R η) (hj : η ≤ factor R ^ j)
    (hd : DerAt S n f b) (hn : n ≤ j) :
    factor R ^ n * |evalK f x| ≤ (b : ℝ) := by
  have hp := (factor_pos hR).le
  induction hd with
  | @hyp n f b h =>
    have hneg : -evalK f x ≤ (b : ℝ) := by
      simpa [evalK,Finset.sum_neg_distrib] using hnx f b h
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp (factor_le R))).trans
      (abs_le.mpr ⟨neg_le.mp hneg,hx f b h⟩)
  | zero => simp [evalK]
  | @add n f g b c _ _ ih ih' =>
    rw [eval_sum,Int.cast_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hp n)).trans ?_
    rw [mul_add]
    exact add_le_add (ih hn) (ih' hn)
  | scale d hd _ ih =>
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    rw [eval_zsmul,abs_mul,abs_of_nonneg hd',Int.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih hn) hd'
  | weak _ hbc ih => exact (ih hn).trans (by exact_mod_cast hbc)
  | @cut n f b c d hd h hc ih =>
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hb := ih (by omega)
    rw [eval_zsmul,abs_mul,abs_of_pos hd',mul_left_comm] at hb
    rw [pow_succ',mul_assoc]
    apply contract hR
    · exact (mul_lt_mul_iff_right₀ hd').mp (hb.trans_lt (by exact_mod_cast hc))
    rcases hg f with hz|hr|⟨z,hz,hr⟩
    · exact Or.inl (by rw [hz,abs_zero,mul_zero])
    · have he := hj.trans (pow_le_pow_of_le_one hp (factor_le R) (show n ≤ j by omega))
      exact Or.inr (Or.inl (hr.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))))
    · have he : (R : ℤ) ≤ c := hr.trans (sound (DerAt.cut d hd h hc).forget hz)
      exact Or.inr (Or.inr (by exact_mod_cast he))

theorem survives (hR : 2 ≤ R) (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    (hg : CriticalGap S x R η) (hj : η ≤ factor R ^ j) :
    (factor R ^ j) • x ∈ realFeasible (stage S j) ∧
    -((factor R ^ j) • x) ∈ realFeasible (stage S j) := by
  have ha : ∀ f b, DerAt S j f b → |evalK f ((factor R ^ j) • x)| ≤ (b : ℝ) := by
    intro f b hd
    have he : evalK f ((factor R ^ j) • x) = (factor R ^ j) * evalK f x := by
      simp [evalK,Finset.mul_sum,mul_left_comm]
    rw [he,abs_mul,abs_of_nonneg (pow_nonneg (factor_pos hR).le _)]
    exact retained_bound hR hx hnx hg hj hd le_rfl
  refine ⟨fun f b h => (le_abs_self _).trans (ha f b h),?_⟩
  intro f b h
  have hneg := (neg_le_abs _).trans (ha f b h)
  simpa [evalK,Finset.sum_neg_distrib] using hneg

theorem not_derived (hR : 2 ≤ R) (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    (hg : CriticalGap S x R η) (hj : η ≤ factor R ^ j) (hf : evalK f x ≠ 0)
    (hn : n ≤ j) : ¬ DerAt S n f 0 := by
  intro hd
  have he := retained_bound hR hx hnx hg hj hd hn
  rw [Int.cast_zero] at he
  exact (not_le.mpr (mul_pos (pow_pos (factor_pos hR) _) (abs_pos.mpr hf))) he

/-- A support gap down to fraction 2⁻ʳ excludes a literal target derivation
through R times floor(r/2) rounds, inclusive. -/
theorem block_lower_bound (hR : 2 ≤ R) (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    {r : ℕ} (hg : CriticalGap S x R (1 / (2 ^ r))) (hf : evalK f x ≠ 0)
    (hd : DerAt S n f 0) : R * (r / 2) < n :=
  lt_of_not_ge fun hn => not_derived hR hx hnx hg (many_blocks hR r) hf hn hd

variable [DecidableEq ι] {lo hi : ι → ℤ}

/-- The same points survive in the semantic closure, under the box hypothesis
of the semantic correspondence. -/
theorem survives_closure (hb : BoxAt S 0 lo hi) (hR : 2 ≤ R)
    (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    (hg : CriticalGap S x R η) (hj : η ≤ factor R ^ j) :
    (factor R ^ j) • x ∈ cgClosure^[j] (realFeasible S) ∧
    -((factor R ^ j) • x) ∈ cgClosure^[j] (realFeasible S) := by
  rw [← realFeasible_stage hb]
  exact survives hR hx hnx hg hj

theorem closure_obstruction (hb : BoxAt S 0 lo hi) (hR : 2 ≤ R)
    (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    {r : ℕ} (hg : CriticalGap S x R (1 / (2 ^ r))) (hf : evalK f x ≠ 0)
    (hn : n ≤ R * (r / 2)) :
    ∃ y ∈ cgClosure^[n] (realFeasible S), evalK f y ≠ 0 := by
  have hj := (many_blocks hR r).trans
    (pow_le_pow_of_le_one (factor_pos hR).le (factor_le R) hn)
  refine ⟨_,(survives_closure hb hR hx hnx hg hj).1,?_⟩
  have he : evalK f ((factor R ^ n) • x) = (factor R ^ n) * evalK f x := by
    simp [evalK,Finset.mul_sum,mul_left_comm]
  rw [he]
  exact mul_ne_zero (pow_pos (factor_pos hR) n).ne' hf

end Nightfall.GLN.Price.Cuts.Persistence
end

/-! ## Arithmetic -/
/-! A polynomial times a single exponential with leading exponent 3d/2. -/
namespace Nightfall.GLN.Price.Cuts

theorem rank_square (d : ℕ) (hd : 1 ≤ d) :
    (rounds d (2 * capacity d d) d)^2 ≤ (37*d*(d+1))^2 * (256*d^3)^d := by
  have hsum : ∑ j ∈ Finset.range d, j.factorial ≤ d * d^d := by
    calc
      _ ≤ ∑ _j ∈ Finset.range d, d^d := Finset.sum_le_sum fun j hj =>
        (Nat.factorial_le (Finset.mem_range.mp hj).le).trans (Nat.factorial_le_pow d)
      _ = _ := by simp
  let p := 8 * (d.sqrt+1)
  have he : rounds d (2 * capacity d d) d ≤ 37*d*(d+1) * (p*d)^d := by
    rw [rounds_closed,mul_pow]
    change 1 + d + 3 * (2*p^d) * (d+1) * 6 * _ ≤ _
    have hm := Nat.mul_le_mul_left (3 * (2*p^d) * (d+1)*6) hsum
    have h1 : 1 ≤ p^d := by unfold p; exact Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ d^d := by exact Nat.one_le_pow _ _ hd
    have hh : 1 ≤ d * (p^d*d^d) := Nat.mul_pos hd (Nat.mul_pos h1 h2)
    have ha := Nat.mul_le_mul_right (d+1) hh
    linarith
  have hp : (p*d)^2 ≤ 256*d^3 := by
    have hu : (d.sqrt+1)^2 ≤ 4*d := by
      have hi := Nat.sqrt_le d
      nlinarith [Nat.mul_self_le_mul_self (Nat.sqrt_le_sqrt hd)]
    unfold p
    linarith [Nat.mul_le_mul_right (d^2) hu]
  apply (Nat.pow_le_pow_left he 2).trans
  rw [mul_pow,← pow_mul,Nat.mul_comm d 2,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp d)

end Nightfall.GLN.Price.Cuts

/-! ## PriceRank -/
/-! Uniform rounding depth for priced integer offers and characteristic-zero
matrix targets, conditional on the stated geometric flatness inequality. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι κ γ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder γ]
  {F : κ → ι → ℤ} {c : κ → γ} {C : γ} {B : ℤ} {M : ι → ℤ}

theorem premises_real_iff {x : ι → ℝ} :
    x ∈ realFeasible (premises B F c C) ↔
      (∀ i, |x i| ≤ (B : ℝ)) ∧ ∀ k, c k ≤ C → evalK (F k) x = 0 := by
  constructor
  · intro h
    constructor
    · intro i
      have hp := h (unitV i) B (.inl ⟨rfl,i,.inl rfl⟩)
      have hn := h (-unitV i) B (.inl ⟨rfl,i,.inr rfl⟩)
      rw [minus_ev] at hn
      rw [abs_le]
      have e : evalK (unitV i) x = x i := by simp [evalK,unitV]
      rw [e] at hp hn
      exact ⟨by linarith only [hn],hp⟩
    · intro k hk
      have hp := h (F k) 0 (.inr ⟨rfl,k,hk,.inl rfl⟩)
      have hn := h (-F k) 0 (.inr ⟨rfl,k,hk,.inr rfl⟩)
      rw [minus_ev,Int.cast_zero] at hn
      rw [Int.cast_zero] at hp
      exact le_antisymm hp (neg_nonpos.mp hn)
  · rintro ⟨hb,hk⟩ f b (⟨rfl,i,hf⟩|⟨rfl,k,ha,hf⟩)
    · obtain ⟨hl,hu⟩ := abs_le.mp (hb i)
      have e : evalK (unitV i) x = x i := by simp [evalK,unitV]
      rcases hf with rfl|rfl
      · rw [e]; exact hu
      · rw [minus_ev,e]; linarith only [hl]
    · rcases hf with rfl|rfl
      · rw [hk k ha,Int.cast_zero]
      · rw [minus_ev,hk k ha,neg_zero,Int.cast_zero]

theorem premises_slice : IsSlice (realFeasible (premises B F c C)) (B : ℝ) := by
  intro x
  constructor
  · exact fun hx => ⟨Submodule.subset_span hx,(premises_real_iff.mp hx).1⟩
  · rintro ⟨hx,hb⟩
    exact premises_real_iff.mpr ⟨hb,fun k hk =>
      ev_span (fun _ hu => (premises_real_iff.mp hu).2 k hk) hx⟩

theorem capacity_mono_rank {r s : ℕ} (d : ℕ) (h : r ≤ s) :
    capacity d r ≤ capacity d s :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) _)) _

omit [DecidableEq ι] in
theorem excludes_capacity {K : Set (ι → ℝ)} {H : ℝ} {r : ℕ}
    (hH : 0 < H) (hK : IsSlice K H) (hr : Module.finrank ℝ (intSpan K) ≤ r) :
    Excludes K (2 * capacity (Fintype.card ι) r) := by
  intro x z hx hv
  let d := Fintype.card ι
  let s := Module.finrank ℝ (intSpan K)
  have hle : (2 : ℝ) * capacity d s ≤ (2 : ℝ) * capacity d r := by
    exact_mod_cast Nat.mul_le_mul_left 2 (capacity_mono_rank d hr)
  have hp : 0 < (2 : ℝ) * capacity d s := by unfold capacity; positivity
  have hp' := hp.trans_le hle
  rw [Nat.cast_mul,Nat.cast_ofNat] at hx
  obtain ⟨hs,hb⟩ := (hK _).mp hx
  apply box_squeeze (x := x) hH hK _ hv
  apply (hK _).mpr
  refine ⟨Submodule.smul_mem _ _ (((Submodule.span ℝ K).smul_mem_iff hp'.ne').mp hs),?_⟩
  intro i
  have hi := hb i
  change |2 * (capacity d r : ℝ) * x i| ≤ H at hi
  change |2 * (capacity d s : ℝ) * x i| ≤ H
  rw [abs_mul,abs_of_pos hp'] at hi
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hi

omit [DecidableEq ι] in
theorem survivor_rank_le (K : Set (ι → ℝ)) :
    Module.finrank ℝ (intSpan K) ≤ Fintype.card ι := by
  rw [← Module.finrank_fintype_fun_eq_card (R := ℝ) (η := ι)]
  exact Submodule.finrank_le _

/-- The smaller scale from the two-point energy argument and direct
pigeonholing. The second term uses the actual dimension of the survivors. -/
def adaptiveScale (d r : ℕ) := min (2 * capacity d r) ((r+1)^(r+1))

theorem adaptiveScale_pos (d r : ℕ) : 0 < adaptiveScale d r := by
  unfold adaptiveScale capacity
  exact lt_min (by positivity) (by positivity)

omit [DecidableEq ι] in
theorem excludes_adaptive {K : Set (ι → ℝ)} {H : ℝ}
    (hH : 0 < H) (hK : IsSlice K H) :
    Excludes K (adaptiveScale (Fintype.card ι) (Module.finrank ℝ (intSpan K))) := by
  rw [adaptiveScale,min_def]
  split
  · exact excludes_capacity hH hK le_rfl
  · intro x z hx hv
    push_cast at hx
    exact quotient_squeeze_rank hK.convex (hK.zero hH.le) (fun _ h => hK.neg h) hx hv

/-- A matrix-independent bound on nested integer divisions. -/
def depthBudget (d : ℕ) := rounds d (2 * capacity d d) d

theorem near_depth_of_excludes (geo : EmptyFlat ι) (hB : 1 ≤ B) {k m : ℕ}
    (hk : 0 < k) (he : Excludes (realFeasible (premises B F c C)) k)
    (hd : diffDim (realFeasible (premises B F c C)) ≤ m) :
    Near (B : ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C) (rounds (Fintype.card ι) k m) M 0 := by
  refine ⟨?_,fun h => near_iff_der.mpr h.forget⟩
  intro h
  have hpos : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  apply slice_rank geo signed_box_at hpos premises_slice hk he hd
  intro z hz
  obtain ⟨hl,ha⟩ := valid_iff.mp hz
  exact h z hl ha

/-- Cap-specific bound with actual affine dimension and survivor rank. -/
theorem near_depth_adaptive_iff (geo : EmptyFlat ι) (hB : 1 ≤ B) :
    let K := realFeasible (premises B F c C)
    let d := Fintype.card ι
    Near (B : ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C)
        (rounds d (adaptiveScale d (Module.finrank ℝ (intSpan K))) (diffDim K)) M 0 := by
  have hpos : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  exact near_depth_of_excludes geo hB (adaptiveScale_pos _ _)
    (excludes_adaptive hpos premises_slice) le_rfl

/-- A pair of supplied rank bounds suffices, independently of the target. -/
theorem near_depth_rank_iff (geo : EmptyFlat ι) (hB : 1 ≤ B) {r m : ℕ}
    (hr : Module.finrank ℝ (intSpan (realFeasible (premises B F c C))) ≤ r)
    (hd : diffDim (realFeasible (premises B F c C)) ≤ m) :
    Near (B : ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C)
        (rounds (Fintype.card ι) (2 * capacity (Fintype.card ι) r) m) M 0 := by
  have hpos : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  exact near_depth_of_excludes geo hB (by unfold capacity; positivity)
    (excludes_capacity hpos premises_slice hr) hd

/-- One common dimension-only depth suffices for every integral target,
height at least one, ordered price scale, offer family and price cap. -/
theorem near_depth_iff (geo : EmptyFlat ι) (hB : 1 ≤ B) :
    Near (B : ℚ) (Pool F c C) M ↔
      DerAt (premises B F c C) (depthBudget (Fintype.card ι)) M 0 :=
  near_depth_rank_iff geo hB (survivor_rank_le _) (diffDim_le _)

variable {K : Type} [Field K] [CharZero K] {T : ι → K} {p : κ → ℝ} {P : ℝ}

/-- Integral coordinate certificates sharing a common upper bound on cut depth. -/
def CertificateAt (n : ℕ) (B : ℤ) (F : κ → ι → ℤ) (p : κ → ℝ) (P : ℝ) (T : ι → K) :
    Prop :=
  ∃ (J : Type) (_ : Fintype J) (M : J → ι → ℤ) (a : J → K),
    Fintype.card J ≤ Fintype.card ι ∧ (∀ i, T i = ∑ j, a j * (M j i : K)) ∧
    ∀ j, DerAt (premises B F p P) n (M j) 0

omit [CharZero K] in
theorem certificateAt_iff (geo : EmptyFlat ι) (hB : 1 ≤ B) :
    Certificate B F p P T ↔
      CertificateAt (depthBudget (Fintype.card ι)) B F p P T := by
  constructor
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (near_depth_iff geo hB).mp (near_iff_der.mpr (h j))⟩
  · rintro ⟨J,hJ,M,a,hc,he,h⟩
    exact ⟨J,hJ,M,a,hc,he,fun j => (h j).forget⟩

theorem field_depth_iff (geo : EmptyFlat ι) (hB : 1 ≤ B) :
    Recovers B F p P T ↔
      CertificateAt (depthBudget (Fintype.card ι)) B F p P T :=
  certificate_iff.trans (certificateAt_iff geo hB)

variable [Fintype κ] {L : Finset (ι → ℤ)} {G : (ι → ℤ) → ι → ℤ}

theorem Paired.direction_depth_iff (a : Paired B F p L G)
    (geo : EmptyFlat ι) (hB : 1 ≤ B) {l : ι → ℤ} (hl : l ∈ L) :
    DerAt (premises B F p P) (depthBudget (Fintype.card ι)) (G l) 0 ↔
      hitPrice F p l ≤ ↑P :=
  (near_depth_iff geo hB).symm.trans (near_iff_der.trans (a.direction_price hl))

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {D : κ → Matrix α β ℤ} {H : ℝ} {U : Matrix α β K}

theorem near_matrix_depth_iff (geo : EmptyFlat (α × β)) (hH : 1 ≤ H) :
    NearMatrix H (offered D p P) U ↔
      CertificateAt (depthBudget (Fintype.card (α × β))) ⌊H⌋ (flat ∘ D) p P (entries U) :=
  field_matrix_iff.trans (field_depth_iff geo (Int.le_floor.mpr (by simpa using hH)))

theorem least_matrix_depth_iff (geo : EmptyFlat (α × β)) (hH : 1 ≤ H) :
    IsLeast {q | ∃ W : Finset (Matrix α β ℤ), W ⊆ offered D p q ∧ NearMatrix H W U} P ↔
      CertificateAt (depthBudget (Fintype.card (α × β))) ⌊H⌋ (flat ∘ D) p P (entries U) ∧
      ∃ L, BddMatrix H L ∧ matrixPair L U ≠ 0 ∧ ∀ k, p k < P → matrixPair L (D k) = 0 := by
  have hb : 1 ≤ ⌊H⌋ := Int.le_floor.mpr (by simpa using hH)
  rw [least_matrix_certificate,certificateAt_iff geo hb]

/-- One bounded test family with simultaneous, bounded-depth proofs for
every finite label. The family precedes field, target and cap choices. -/
theorem universal_matrix_depth (geo : EmptyFlat (α × β)) (hH : 1 ≤ H)
    (D : κ → Matrix α β ℤ) (p : κ → ℝ) :
    ∃ L G, Paired ⌊H⌋ (flat ∘ D) p L G ∧
      (∀ l ∈ L, ∀ P : ℝ, hitPrice (flat ∘ D) p l ≤ ↑P ↔
        DerAt (premises ⌊H⌋ (flat ∘ D) p P)
          (depthBudget (Fintype.card (α × β))) (G l) 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (U : Matrix α β K) (P : ℝ),
        (NearMatrix H (offered D p P) U ↔
          panelPrice L (flat ∘ D) p (entries U) ≤ quote P) ∧
        (NearMatrix H (offered D p P) U ↔
          CertificateAt (depthBudget (Fintype.card (α × β))) ⌊H⌋
            (flat ∘ D) p P (entries U)) := by
  have hb : 1 ≤ ⌊H⌋ := Int.le_floor.mpr (by simpa using hH)
  obtain ⟨L,G,a⟩ := paired_exists hb (flat ∘ D) p
  exact ⟨L,G,a,fun _ hl _ => (a.direction_depth_iff geo hb hl).symm,
    fun _ _ _ _ _ => ⟨field_matrix_iff.trans a.price_iff,near_matrix_depth_iff geo hH⟩⟩

end Nightfall.GLN.Price.Cuts
end

/-! ## Finite -/
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-! Finite constants for the example in 258 coordinates.
These endpoints check the numerical union bound and the persistence
implication. The existence and embedding of the body are written proofs. -/
namespace Nightfall.GLN.Price.Cuts.Persistence

/-- The first event has mass at most one half. The second event has mass
at most 8 times the number of small nonzero horizontal normals over 2^410.
The comparison below is the strict total bound, after clearing denominators. -/
theorem probability_258 :
    2^766 + 8 * (3^256 - 1) * 2^357 < (2^767 : ℕ) := by
  decide

theorem volume_258 :
    (2:ℕ)^767 * 2^256 * 2 = 16^256 := by decide

variable {ι : Type} [Fintype ι] {S : Rules ι} {x : ι → ℝ} {f : ι → ℤ}

theorem witness_258 (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    (hg : CriticalGap S x 2 (1 / (2 ^ 357))) (hf : evalK f x ≠ 0)
    {n : ℕ} (hd : DerAt S n f 0) : 358 ≤ n := by
  have he : (1:ℝ) / (2 ^ 357) ≤ factor 2 ^ 357 := by
    rw [show factor 2 = (2:ℝ)⁻¹ by norm_num [factor],inv_pow,one_div]
  exact Nat.succ_le_of_lt (lt_of_not_ge fun hn =>
    not_derived (by decide) hx hnx hg he hf hn hd)

theorem separation_258 [DecidableEq ι] {lo hi : ι → ℤ} (hb : BoxAt S 0 lo hi)
    (hx : x ∈ realFeasible S) (hnx : -x ∈ realFeasible S)
    (hg : CriticalGap S x 2 (1 / (2 ^ 357))) (hf : evalK f x ≠ 0) :
    ∃ y ∈ cgClosure^[357] (realFeasible S), evalK f y ≠ 0 := by
  have he : (1:ℝ) / (2 ^ 357) ≤ factor 2 ^ 357 := by
    rw [show factor 2 = (2:ℝ)⁻¹ by norm_num [factor],inv_pow,one_div]
  refine ⟨_,(survives_closure hb (by decide : 2 ≤ 2) hx hnx hg he).1,?_⟩
  rw [ev_smul]
  exact mul_ne_zero (pow_ne_zero _ (factor_pos (by decide : 2 ≤ 2)).ne') hf

end Nightfall.GLN.Price.Cuts.Persistence

/-! ## Adaptive -/
/-! Variable contraction factors. The support condition is checked before each round. -/
noncomputable section
namespace Nightfall.GLN.Price.Cuts.Persistence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Rules ι} {x : ι → ℝ}
  {lo hi f : ι → ℤ} {R n j : ℕ} {η a : ℝ}

def ratio (R : ℕ) : ℝ := R / ((R : ℝ) + 1)

def Alive (S : Rules ι) (x : ι → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  a • x ∈ cgClosure^[n] (realFeasible S) ∧ -(a • x) ∈ cgClosure^[n] (realFeasible S)

omit [DecidableEq ι] in
theorem start_alive (h : x ∈ realFeasible S) (h' : -x ∈ realFeasible S) :
    Alive S x 0 1 := by simpa [Alive] using And.intro h h'

omit [DecidableEq ι] in
theorem ratio_pos (h : 1 ≤ R) : 0 < ratio R := by
  unfold ratio
  positivity

omit [DecidableEq ι] in
theorem ratio_le (R : ℕ) : ratio R ≤ 1 :=
  (div_le_one (by positivity : 0 < (R : ℝ)+1)).mpr (by linarith)

theorem Alive.advance (hb : BoxAt S 0 lo hi) (hR : 1 ≤ R) (h : Alive S x n a)
    (hg : CriticalGap S x R η) (ha : η ≤ a) : Alive S x (n+1) (ratio R * a) := by
  have key : ∀ (g : ι → ℤ) (b : ℤ), (∃ u : ℝ, u < (b : ℝ) + 1 ∧
      ∀ y ∈ cgClosure^[n] (realFeasible S), evalK g y ≤ u) →
      |evalK g ((ratio R * a) • x)| ≤ (b : ℝ) := by
    rintro g b ⟨u,hu,hs⟩
    have hv : |evalK g (a • x)| ≤ u := by
      have hh := hs _ h.2
      rw [ev_minus] at hh
      exact abs_le.mpr ⟨neg_le.mp hh,hs _ h.1⟩
    have big : evalK g x = 0 ∨ (R : ℝ) ≤ (b : ℝ) := by
      suffices hd : evalK g x = 0 ∨ (R : ℝ) ≤ u by
        rcases hd with h0|hr
        · exact Or.inl h0
        have ht : (R : ℤ) < b+1 := by exact_mod_cast hr.trans_lt hu
        exact Or.inr (by exact_mod_cast (show (R : ℤ) ≤ b by omega))
      rcases hg g with h0|hr|⟨z,hz,hb'⟩
      · exact Or.inl h0
      · rw [ev_smul,abs_mul] at hv
        exact Or.inr ((hr.trans (mul_le_mul_of_nonneg_right
          (ha.trans (le_abs_self a)) (abs_nonneg _))).trans hv)
      · have hz' : integral ℝ z ∈ cgClosure^[n] (realFeasible S) := by
          rw [← realFeasible_stage hb]
          intro l c hc
          rw [ev_int]
          exact_mod_cast sound (DerAt.forget hc) hz
        have he := hs _ hz'
        rw [ev_int] at he
        exact Or.inr (le_trans (by exact_mod_cast hb' : (R : ℝ) ≤ (pairZ z g : ℝ)) he)
    rcases big with h0|hr
    · have ht : (0 : ℝ) < (b : ℝ) + 1 := (abs_nonneg _).trans_lt (hv.trans_lt hu)
      have ht' : (0 : ℤ) < b + 1 := by exact_mod_cast ht
      rw [ev_smul,h0,mul_zero,abs_zero]
      exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    · rw [mul_smul,ev_smul,abs_mul,abs_of_pos (ratio_pos hR)]
      apply le_trans (mul_le_mul_of_nonneg_left (hv.trans hu.le) (ratio_pos hR).le)
      rw [ratio,div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity : 0 < (R : ℝ)+1)).mpr (by nlinarith)
  unfold Alive
  rw [Function.iterate_succ_apply']
  refine ⟨fun g b hc => (le_abs_self _).trans (key g b hc),?_⟩
  intro g b hc
  rw [ev_minus]
  exact (neg_le_abs _).trans (key g b hc)

theorem Alive.run (hb : BoxAt S 0 lo hi) (hR : 1 ≤ R) (h : Alive S x n a)
    (hg : CriticalGap S x R η) (ha : 0 < a)
    (hlim : η ≤ ratio R ^ (j-1) * a) : Alive S x (n+j) (ratio R ^ j * a) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have prev := ih (hlim.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (ratio_pos hR).le (ratio_le R) (by omega)) ha.le))
    rw [pow_succ',mul_assoc,Nat.add_succ]
    exact Alive.advance hb hR prev hg hlim

theorem Alive.depth (hb : BoxAt S 0 lo hi) (h : Alive S x n a)
    (ha : 0 < a) (hf : evalK f x ≠ 0) (hd : DerAt S j f 0) : n < j := by
  by_contra! hn
  have h1 := (hd.mono hn).cg_valid hb _ h.1
  have h2 := (hd.mono hn).cg_valid hb _ h.2
  rw [ev_minus] at h2
  have he : evalK f (a • x) = 0 := by push_cast at h1 h2; linarith
  rw [ev_smul] at he
  exact mul_ne_zero ha.ne' hf he


/- The quotient radius itself gives a support condition at threshold one. -/
omit [DecidableEq ι] in
theorem radius_gap {k : ℝ} (hk : 0 < k)
    (hs : ∀ z, Valid S z → Valid S (-z)) {w : ι → ℤ}
    (hw : x - k • integral ℝ w ∈ intSpan (realFeasible S)) :
    CriticalGap S x 1 (1 / k) := by
  intro g
  by_cases ho : ∀ z, Valid S z → pairZ z g = 0
  · have he := ev_intSpan (fun z hz => ho z ((valid_iff_integral_real S z).mpr hz)) hw
    have he' : evalK g x = k * (pairZ w g : ℝ) := by
      rw [sub_eq_add_neg,ev_add,ev_minus,ev_smul,ev_int] at he
      linarith
    by_cases hz : pairZ w g = 0
    · exact Or.inl (by rw [he',hz,Int.cast_zero,mul_zero])
    right; left
    rw [he',abs_mul,abs_of_pos hk,← mul_assoc,one_div,inv_mul_cancel₀ hk.ne',one_mul]
    have ht : (1 : ℤ) ≤ |pairZ w g| := by have := abs_pos.mpr hz; omega
    exact_mod_cast ht
  · push Not at ho
    obtain ⟨z,hz,he⟩ := ho
    right; right
    rcases lt_or_gt_of_ne he with hneg|hpos
    · refine ⟨-z,hs z hz,?_⟩
      have he' : pairZ (-z) g = -pairZ z g := by simp [pairZ,Finset.sum_neg_distrib]
      rw [he']
      exact_mod_cast (show (1 : ℤ) ≤ -pairZ z g by omega)
    · exact ⟨z,hz,by exact_mod_cast (show (1 : ℤ) ≤ pairZ z g by omega)⟩

theorem radius_survives {k : ℝ} (hk : 2 ^ (j-1) ≤ k)
    (hb : BoxAt S 0 lo hi) (hs : ∀ z, Valid S z → Valid S (-z)) {w : ι → ℤ}
    (hw : x - k • integral ℝ w ∈ intSpan (realFeasible S))
    (h : x ∈ realFeasible S) (h' : -x ∈ realFeasible S) :
    Alive S x j (1 / 2 ^ j) := by
  have hp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h1 : ratio 1 = (2 : ℝ)⁻¹ := by norm_num [ratio]
  have hc : 1 / k ≤ ratio 1 ^ (j-1) * 1 := by
    rw [h1,inv_pow,mul_one,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hk
  simpa [h1,one_div] using (start_alive h h').run hb (by decide : 1 ≤ 1)
    (radius_gap hp hs hw) (by norm_num) hc (j := j)

set_option exponentiation.threshold 1500
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/- A single union bound for all three small-normal exceptions,
counting a and -a together. -/
theorem budget_258 :
    2^720 + (3^256 - 1)*2^313 + (5^256 - 1)*2^123 + (7^256 - 1) < (2^721 : ℕ) := by
  decide

def last258 : ℝ :=
  ratio 1 ^ 409 * (ratio 2 ^ 326 * (ratio 3 ^ 298 * (ratio 4 ^ 137 * 1)))

theorem schedule_258 (hb : BoxAt S 0 lo hi) (h : x ∈ realFeasible S)
    (h' : -x ∈ realFeasible S)
    (hg4 : CriticalGap S x 4 (4/2^46))
    (hg3 : CriticalGap S x 3 (3/2^169))
    (hg2 : CriticalGap S x 2 (2/2^359))
    (hg1 : CriticalGap S x 1 (1/2^767)) :
    Alive S x 1170 last258 := by
  have h4 := (start_alive h h').run hb (by decide : 1 ≤ 4) hg4
    (by norm_num) (j := 137) (by norm_num [ratio])
  have h3 := h4.run hb (by decide : 1 ≤ 3) hg3
    (by unfold ratio; positivity) (j := 298) (by norm_num [ratio])
  have h2 := h3.run hb (by decide : 1 ≤ 2) hg2
    (by unfold ratio; positivity) (j := 326) (by norm_num [ratio])
  exact h2.run hb (by decide : 1 ≤ 1) hg1
    (by unfold ratio; positivity) (j := 409) (by norm_num [ratio])

theorem lower_258 (hb : BoxAt S 0 lo hi) (h : x ∈ realFeasible S)
    (h' : -x ∈ realFeasible S)
    (hg4 : CriticalGap S x 4 (4/2^46))
    (hg3 : CriticalGap S x 3 (3/2^169))
    (hg2 : CriticalGap S x 2 (2/2^359))
    (hg1 : CriticalGap S x 1 (1/2^767))
    (hf : evalK f x ≠ 0) (hd : DerAt S j f 0) : 1171 ≤ j :=
  (schedule_258 hb h h' hg4 hg3 hg2 hg1).depth hb
    (by unfold last258 ratio; positivity) hf hd
end Nightfall.GLN.Price.Cuts.Persistence
end

/-! ## Generation -/
/-! A finite generating family for the first literal cut stage of a finite system.
The coefficients and right sides of the extra generators are bounded by
the corresponding sums of absolute input entries. -/
namespace Nightfall.GLN.Price.Cuts

namespace Generation

variable {ι : Type} {S T : Rules ι} {n : ℕ} {f : ι → ℤ} {b c d : ℤ}

def rows (S : Rules ι) : Set ((ι → ℤ) × ℤ) := {p | S p.1 p.2}

/-- Every depth-zero proof is an integer combination followed by weakening. -/
theorem linear [Fintype (rows S)] (h : DerAt S n f b) (hn : n = 0) :
    ∃ w : rows S → ℤ, (∀ p, 0 ≤ w p) ∧
      (∑ p, w p • p.val.1) = f ∧ (∑ p, w p * p.val.2) ≤ b := by
  classical
  induction h with
  | @hyp n f b h =>
    let q : rows S := ⟨(f,b),h⟩
    refine ⟨fun p => if p = q then 1 else 0,fun p => by by_cases he : p = q <;> simp [he],?_,?_⟩
    · simp [ite_smul,q]
    · simp [ite_mul,q]
  | zero => exact ⟨0,fun _ => le_rfl,by simp,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu,hu',hu''⟩ := ih hn
    obtain ⟨v,hv,hv',hv''⟩ := jh hn
    refine ⟨fun p => u p + v p,fun p => add_nonneg (hu _) (hv _),?_,?_⟩
    · simp only [add_smul,Finset.sum_add_distrib,hu',hv']
    · simp only [add_mul,Finset.sum_add_distrib]
      exact add_le_add hu'' hv''
  | scale d hd _ ih =>
    obtain ⟨u,hu,hu',hu''⟩ := ih hn
    refine ⟨fun p => d * u p,fun p => mul_nonneg hd (hu _),?_,?_⟩
    · rw [← hu',Finset.smul_sum]
      simp only [mul_smul]
    · simp only [mul_assoc,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hu'' hd
  | weak _ hle ih =>
    obtain ⟨u,hu,hu',hu''⟩ := ih hn
    exact ⟨u,hu,hu',hu''.trans hle⟩
  | cut => contradiction

private theorem rem_bound {J : Type} [Fintype J] (w v : J → ℤ) (hd : 0 < d) :
    |∑ p, w p % d * v p| ≤ d * ∑ p, |v p| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_mul,abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
  exact mul_le_mul_of_nonneg_right (Int.emod_lt_of_pos _ hd).le (abs_nonneg _)

private theorem rem_split {J : Type} [Fintype J] (w v : J → ℤ) (d : ℤ) :
    (∑ p, w p % d * v p) + d * (∑ p, (w p / d) * v p) = ∑ p, w p * v p := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc,← add_mul,Int.emod_add_mul_ediv]

private theorem floor_bound {a M : ℤ} (hd : 0 < d) (ha : |a| ≤ d*M) :
    a/d ∈ Set.Icc (-M) M := by
  have h1 := (abs_le.mp ha).1
  have h2 := (abs_le.mp ha).2
  have hl : -M ≤ a/d := by
    by_contra! h
    have h' := (Int.ediv_lt_iff_lt_mul hd).mp h
    nlinarith
  have hh := Int.ediv_mul_le a hd.ne'
  exact ⟨hl,(mul_le_mul_iff_left₀ hd).mp (by nlinarith)⟩

variable [Fintype (rows S)]

def sizeF (S : Rules ι) [Fintype (rows S)] (i : ι) : ℤ :=
  ∑ p : rows S, |p.val.1 i|

def sizeB (S : Rules ι) [Fintype (rows S)] : ℤ :=
  ∑ p : rows S, |p.val.2|

/-- Transfer one division by peeling off the integral quotient of each multiplier. -/
theorem transfer_cut (hd : 0 < d) (h : DerAt S 0 (d • f) b) (hlt : b < d*(c+1))
    (hT : ∀ g u, S g u → DerAt T 1 g u)
    (hsmall : ∀ g u, DerAt S 1 g u →
      (∀ i, g i ∈ Set.Icc (-sizeF S i) (sizeF S i)) →
      u ∈ Set.Icc (-sizeB S) (sizeB S) → DerAt T 1 g u) :
    DerAt T 1 f c := by
  obtain ⟨w,hw,hf,hb⟩ := linear h rfl
  let g := ∑ p : rows S, (w p / d) • p.val.1
  let u := ∑ p : rows S, (w p / d) * p.val.2
  let v := ∑ p : rows S, w p % d * p.val.2
  have hg : DerAt T 1 g u :=
    DerAt.sum Finset.univ (fun p : rows S => (w p / d) • p.val.1)
      (fun p => (w p / d) * p.val.2) fun p =>
      (hT _ _ p.property).scale _ (Int.ediv_nonneg (hw p) hd.le)
  have hr : (∑ p : rows S, (w p % d) • p.val.1) = d • (f-g) := by
    funext i
    have hi := congrFun hf i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi
    simp only [g,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_sub]
    exact eq_sub_of_add_eq ((rem_split w (fun p => p.val.1 i) d).trans hi)
  have hv : DerAt S 0 (d • (f-g)) v := by
    rw [← hr]
    exact DerAt.sum Finset.univ (fun p : rows S => (w p % d) • p.val.1)
      (fun p => w p % d * p.val.2) fun p =>
      .scale _ (Int.emod_nonneg _ hd.ne') (.hyp p.property)
  have hc : DerAt S 1 (f-g) (v/d) := by
    apply DerAt.cut d hd hv
    rw [mul_comm]
    exact (Int.ediv_lt_iff_lt_mul hd).mp (by omega)
  have hs : DerAt T 1 (f-g) (v/d) := by
    refine hsmall _ _ hc ?_ (floor_bound hd (rem_bound w (fun p => p.val.2) hd))
    intro i
    have hi := congrFun hr i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi
    have hh := rem_bound w (fun p => p.val.1 i) hd
    rw [hi,abs_mul,abs_of_pos hd] at hh
    exact abs_le.mp ((mul_le_mul_iff_right₀ hd).mp hh)
  have hu : v + d*u < d*(c+1) :=
    (rem_split w (fun p => p.val.2) d).trans_lt (hb.trans_lt hlt)
  have hu' : v/d < c-u+1 := (Int.ediv_lt_iff_lt_mul hd).mpr (by nlinarith)
  have hh := hs.add hg
  rw [sub_add_cancel] at hh
  exact hh.weak (by omega)

theorem transfer (hT : ∀ g u, S g u → DerAt T 1 g u)
    (hsmall : ∀ g u, DerAt S 1 g u →
      (∀ i, g i ∈ Set.Icc (-sizeF S i) (sizeF S i)) →
      u ∈ Set.Icc (-sizeB S) (sizeB S) → DerAt T 1 g u)
    (h : DerAt S n f b) (hn : n ≤ 1) : DerAt T 1 f b := by
  induction h with
  | hyp h => exact hT _ _ h
  | zero => exact .zero
  | add _ _ ih jh => exact .add (ih hn) (jh hn)
  | scale d hd _ ih => exact .scale d hd (ih hn)
  | weak _ hle ih => exact .weak (ih hn) hle
  | @cut k g u v d hd h hlt _ =>
    have he : k = 0 := by omega
    subst k
    exact transfer_cut hd h hlt hT hsmall

end Generation

open Generation in
/-- A finite subset of the first stage generates that entire stage under
addition, nonnegative integral scaling and weakening. No boundedness is needed. -/
theorem stage_one_finite {ι : Type} [Fintype ι] {S : Rules ι}
    (hS : Set.Finite {p : (ι → ℤ) × ℤ | S p.1 p.2}) :
    ∃ A : Finset ((ι → ℤ) × ℤ), (∀ p ∈ A, DerAt S 1 p.1 p.2) ∧
      ∀ T : Rules ι, (∀ p ∈ A, DerAt T 1 p.1 p.2) →
        ∀ f b, DerAt S 1 f b → DerAt T 1 f b := by
  classical
  let _ : Fintype (rows S) := hS.fintype
  let F : Set (ι → ℤ) := {g | ∀ i, g i ∈ Set.Icc (-sizeF S i) (sizeF S i)}
  let B := Set.Icc (-sizeB S) (sizeB S)
  have hF : F.Finite := Set.Finite.pi' fun i => Set.finite_Icc _ _
  have hB : B.Finite := Set.finite_Icc _ _
  let D := {p : (ι → ℤ) × ℤ | DerAt S 1 p.1 p.2}
  have hA : (rows S ∪ ((F ×ˢ B) ∩ D)).Finite :=
    hS.union ((hF.prod hB).inter_of_left D)
  refine ⟨hA.toFinset,?_,?_⟩
  · intro p hp
    rcases hA.mem_toFinset.mp hp with hs | hs
    · exact .hyp hs
    · exact hs.2
  · intro T hT f b h
    apply transfer (S := S) (T := T) _ _ h le_rfl
    · intro g u hs
      exact hT (g,u) (hA.mem_toFinset.mpr (.inl hs))
    · intro g u hu hg hb
      exact hT (g,u) (hA.mem_toFinset.mpr (.inr ⟨⟨hg,hb⟩,hu⟩))

end Nightfall.GLN.Price.Cuts

/-! ## Merge -/
/-! A merge of two equations that preserves every fixed positive-depth proof
for all sufficiently large integer multipliers. -/
namespace Nightfall.GLN.Price.Cuts.Merge
open Filter
variable {ι : Type} {S T : Rules ι} {u v f : ι → ℤ} {c t d C N : ℤ} {n : ℕ}

def Joined (S : Rules ι) (u v : ι → ℤ) := face (face S u 0) v 0
def Packed (S : Rules ι) (u v : ι → ℤ) (N : ℤ) := face S (u + N • v) 0

def Both (S : Rules ι) (n : ℕ) (u : ι → ℤ) :=
  DerAt S n u 0 ∧ DerAt S n (-u) 0

theorem both_face (S : Rules ι) (n : ℕ) (u : ι → ℤ) : Both (face S u 0) n u :=
  ⟨.hyp (.inl (.inr ⟨rfl,rfl⟩)),.hyp (.inr ⟨rfl,by simp⟩)⟩

theorem Both.scale (h : Both S n u) (a : ℤ) : DerAt S n (a • u) 0 := by
  rcases le_total 0 a with hp|hn
  · simpa using DerAt.scale a hp h.1
  · simpa using DerAt.scale (-a) (by omega) h.2

theorem Both.elim (hu : Both T n u) (h : ∀ g b, S g b → DerAt T n g b) :
    ∀ g b, face S u 0 g b → DerAt T n g b := by
  rintro g b ((hs|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
  · exact h _ _ hs
  · exact hu.1
  · simpa using hu.2

theorem unpack_free (h : DerAt (face S u 0) n f c) (hn : n = 0) :
    ∃ a : ℤ, DerAt S 0 (f + a • u) c := by
  induction h with
  | hyp h =>
    rcases h with (hs|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · exact ⟨0,by simpa using DerAt.hyp (n := 0) hs⟩
    · exact ⟨-1,by simpa using DerAt.zero (S := S) (n := 0)⟩
    · exact ⟨1,by simpa using DerAt.zero (S := S) (n := 0)⟩
  | zero => exact ⟨0,by simpa using DerAt.zero (S := S) (n := 0)⟩
  | @add n f g b c _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih hn
    obtain ⟨b,hb⟩ := jh hn
    exact ⟨a+b,by rw [add_smul,add_add_add_comm f g]; exact .add ha hb⟩
  | scale d hd _ ih =>
    obtain ⟨a,ha⟩ := ih hn
    exact ⟨d*a,by rw [mul_smul,← smul_add]; exact .scale d hd ha⟩
  | weak _ hbc ih =>
    obtain ⟨a,ha⟩ := ih hn
    exact ⟨a,.weak ha hbc⟩
  | cut => contradiction

theorem unpack_eq (hp : DerAt S 0 u C) (hm : DerAt S 0 (-u) C)
    (hN : C < N) (hN' : 0 < N) : Both (Packed S u v N) 1 v := by
  have h := both_face S 0 (u + N • v)
  constructor
  · apply DerAt.cut N hN' (b := C) _ (by simpa using hN)
    simpa [Packed,add_right_comm] using h.1.add (hm.on_face (u + N • v) 0)
  · apply DerAt.cut N hN' (b := C) _ (by simpa using hN)
    simpa [Packed,neg_add_rev] using h.2.add (hp.on_face (u + N • v) 0)

theorem unpack_all (hp : DerAt S 0 u C) (hm : DerAt S 0 (-u) C)
    (hN : C < N) (hN' : 0 < N) :
    ∀ g b, Joined S u v g b → DerAt (Packed S u v N) 1 g b := by
  have h : Both (Packed S u v N) 1 (u + N • v) := both_face _ _ _
  have hv := unpack_eq (v := v) hp hm hN hN'
  have hu : Both (Packed S u v N) 1 u := by
    constructor
    · simpa using h.1.add (hv.scale (-N))
    · simpa [neg_add_rev,add_right_comm] using h.2.add (hv.scale N)
  exact hv.elim (hu.elim (fun _ _ hs => .hyp (.inl (.inl hs))))


theorem shift_cut (hp : DerAt S 0 u C) (hm : DerAt S 0 (-u) C)
    (hC : 0 ≤ C) (hd : 0 < d)
    (h : DerAt (Joined S u v) 0 (d • f) c) (hc : c < d * (t+1))
    (hN : d * C < N) : DerAt (Packed S u v N) 1 f t := by
  have hn : C < N := lt_of_le_of_lt (by nlinarith) hN
  have hn' := hC.trans_lt hn
  obtain ⟨b,hb⟩ := unpack_free h rfl
  obtain ⟨a,ha⟩ := unpack_free hb rfl
  let q := (b-N*a)/d
  let r := (b-N*a)%d
  have hr : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hd
  have he : r + d*q = b-N*a := Int.emod_add_mul_ediv _ _
  have hh : Both (Packed S u v N) 0 (u + N • v) := both_face _ _ _
  have h0 := (DerAt.scale N hn'.le (ha.on_face (u + N • v) 0)).add
    (hh.scale (-(N*a+r)))
  have h1 := h0.add (DerAt.scale r hr (hp.on_face (u + N • v) 0))
  have hid : N • (d • f + b • v + a • u) + (-(N*a+r)) • (u + N • v) + r • u =
      (N*d) • (f + q • v) := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    linear_combination -N * v i * he
  rw [hid,add_zero] at h1
  have hlt : N*c + r*C < N*d*(t+1) := by
    have ha' : r*C < N := (mul_le_mul_of_nonneg_right hrd.le hC).trans_lt hN
    have hm' := mul_le_mul_of_nonneg_left (show c+1 ≤ d*(t+1) by omega) hn'.le
    nlinarith
  have hv := unpack_eq (v := v) hp hm hn hn'
  have hcut := DerAt.cut (N*d) (mul_pos hn' hd) h1 hlt
  simpa [Packed] using hcut.add (hv.scale (-q))

theorem first_transfer (hp : DerAt S 0 u C) (hm : DerAt S 0 (-u) C) (hC : 0 ≤ C)
    (h : DerAt (Joined S u v) n f c) (hn : n = 1) :
    ∀ᶠ N : ℤ in atTop, DerAt (Packed S u v N) 1 f c := by
  induction h with
  | hyp h =>
    filter_upwards [eventually_gt_atTop C] with N hN
    exact unpack_all hp hm hN (hC.trans_lt hN) _ _ h
  | zero => exact Eventually.of_forall fun _ => .zero
  | add _ _ ih jh =>
    filter_upwards [ih hn,jh hn] with N ha hb
    exact .add ha hb
  | scale d hd _ ih => exact (ih hn).mono fun _ hh => .scale d hd hh
  | weak _ hbc ih => exact (ih hn).mono fun _ hh => .weak hh hbc
  | @cut k f b c d hd h hc _ =>
    have hk : k = 0 := by omega
    subst k
    filter_upwards [eventually_gt_atTop (d*C)] with N hN
    exact shift_cut hp hm hC hd h hc hN

def Small (S : Rules ι) : Prop := Set.Finite {p : (ι → ℤ) × ℤ | S p.1 p.2}

theorem Small.face0 (hs : Small S) (u : ι → ℤ) : Small (face S u 0) := by
  unfold Small at *
  apply ((hs.insert (u,0)).insert (-u,0)).subset
  rintro ⟨g,b⟩ h
  change face S u 0 g b at h
  rcases h with (h|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · exact .inr (.inr h)
  · exact .inr (.inl rfl)
  · exact .inl (by simp)

theorem unpack_reverse (h : DerAt (Packed S u v N) n f c) :
    DerAt (Joined S u v) n f c := by
  have hv := both_face (face S u 0) 0 v
  have hu := both_face S 0 u
  have hx : Both (Joined S u v) 0 (u + N • v) := by
    constructor
    · simpa only [Joined,zero_add] using (hu.1.on_face v 0).add (hv.scale N)
    · simpa [Joined,neg_add_rev,add_comm] using (hu.2.on_face v 0).add (hv.scale (-N))
  exact h.substitute fun m g b hg => (hx.elim (S := S)
    (fun _ _ h' => ((DerAt.hyp h').on_face u 0).on_face v 0) g b hg).mono (Nat.zero_le m)

theorem stage_congr (he : stage S 1 = stage T 1) (hn : 1 ≤ n) :
    stage S n = stage T n := by
  have hst (U : Rules ι) : stage U n = stage (stage U 1) (n-1) := by
    funext f b
    have h := stage_iff (k := 1) (n := n-1) (S := U) (f := f) (b := b)
    rw [show 1 + (n-1) = n by omega] at h
    exact propext h.symm
  rw [hst S,hst T,he]

variable [Fintype ι]

theorem merge_all (hs : Small S) (hp : DerAt S 0 u C) (hm : DerAt S 0 (-u) C)
    (hC : 0 ≤ C) (v : ι → ℤ) :
    ∀ᶠ N : ℤ in atTop, ∀ n : ℕ, 1 ≤ n →
      stage (Joined S u v) n = stage (Packed S u v N) n := by
  obtain ⟨A,hA,hgen⟩ := stage_one_finite (S := Joined S u v) ((hs.face0 u).face0 v)
  have hl : ∀ᶠ N : ℤ in atTop, ∀ p ∈ A, DerAt (Packed S u v N) 1 p.1 p.2 :=
    (eventually_all_finset A).mpr fun p he => first_transfer hp hm hC (hA p he) rfl
  filter_upwards [hl] with N h
  intro n hn
  apply stage_congr _ hn
  funext g b
  exact propext ⟨hgen _ h _ _,unpack_reverse⟩

variable [DecidableEq ι] {lo hi : ι → ℤ}

def withRows (S : Rules ι) : List (ι → ℤ) → Rules ι
  | [] => S
  | u::us => face (withRows S us) u 0

omit [Fintype ι] [DecidableEq ι] in
theorem Small.rows (hs : Small S) (xs : List (ι → ℤ)) : Small (withRows S xs) := by
  induction xs with
  | nil => exact hs
  | cons u _ ih => exact ih.face0 u

omit [Fintype ι] in
theorem box_rows (hb : BoxAt S 0 lo hi) (xs : List (ι → ℤ)) :
    BoxAt (withRows S xs) 0 lo hi := by
  induction xs with
  | nil => exact hb
  | cons u _ ih => exact fun i => ⟨(ih i).1.on_face u 0,(ih i).2.on_face u 0⟩

private theorem cap_form (h : BoxAt S 0 lo hi) (w : ι → ℤ) :
    ∃ b, DerAt S 0 w b := by
  let b := fun i => if 0 ≤ w i then w i * hi i else w i * lo i
  have he (i) : DerAt S 0 (w i • unitV i) (b i) := by
    unfold b
    split
    next hi' => exact .scale _ hi' (h i).1
    next hi' => simpa using DerAt.scale (-w i) (by omega) (h i).2
  refine ⟨∑ i, b i, ?_⟩
  simpa only [expand_units] using DerAt.sum Finset.univ _ _ he

/-- One equation in the original coordinates preserves every positive
literal proof stage of a finite list of signed homogeneous equations. -/
theorem compress (hs : Small S) (hb : BoxAt S 0 lo hi) (u : ι → ℤ) (xs : List (ι → ℤ)) :
    ∃ w, ∀ n : ℕ, 1 ≤ n → stage (withRows S (u::xs)) n = stage (face S w 0) n := by
  induction xs generalizing u with
  | nil => exact ⟨u,fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨a,ha⟩ := cap_form (box_rows hb vs) v
    obtain ⟨b,hb'⟩ := cap_form (box_rows hb vs) (-v)
    let C := max (max a b) 0
    obtain ⟨N,hN⟩ := (merge_all (hs.rows vs) (ha.weak (show a ≤ C by unfold C; omega))
      (hb'.weak (show b ≤ C by unfold C; omega)) (by unfold C; omega) u).exists
    obtain ⟨w,hw⟩ := ih (v + N • u)
    exact ⟨w,fun n hn => (hN n hn).trans (hw n hn)⟩

theorem compress_closures (hs : Small S) (hb : BoxAt S 0 lo hi)
    (u : ι → ℤ) (xs : List (ι → ℤ)) :
    ∃ w, ∀ n : ℕ, 1 ≤ n →
      stage (withRows S (u::xs)) n = stage (face S w 0) n ∧
      cgClosure^[n] (realFeasible (withRows S (u::xs))) =
      cgClosure^[n] (realFeasible (face S w 0)) := by
  obtain ⟨w,hw⟩ := compress hs hb u xs
  have hb' : BoxAt (face S w 0) 0 lo hi := box_rows hb [w]
  refine ⟨w,fun n hn => ⟨hw n hn,?_⟩⟩
  rw [← realFeasible_stage (box_rows hb (u::xs)),← realFeasible_stage hb',hw n hn]

end Nightfall.GLN.Price.Cuts.Merge
