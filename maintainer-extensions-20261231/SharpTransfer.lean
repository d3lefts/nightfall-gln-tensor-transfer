import OptimalDepth
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Optimal
open Robust

/-- Universal finite-height arithmetic transfer, with n+1 factors, common
finite ambient/tag types, and arbitrary characteristic-zero field. The first n
factor targets have bounded integer coordinates in independent rational families. -/
def ArithmeticTransfer (n : ℕ) (s : ℝ) : Prop :=
  ∀ (ι J τ K : Type) [Fintype ι] [Fintype J] [Fintype τ] [Field K] [CharZero K]
    (L : (Fin (n+1) → ι) → ℤ) (T : Fin (n+1) → ι → K)
    (F : Fin (n+1) → J → ι → ℤ) (q : Fin (n+1) → ℕ) (m : ℝ),
    2 ≤ m → (Fintype.card ι : ℝ) ≤ m → (∀ p, |(L p : ℝ)| ≤ m) →
    (∀ j f, Bounded m (F j f)) →
    ∀ (a : Fin n → τ → K) (t : Fin n → τ → ι → ℤ),
    (∀ j, LinearIndependent ℚ (a j)) → (∀ j k, Bounded m (t j k)) →
    (∀ (j : Fin n) i, T j.castSucc i = ∑ k,a j k*(t j k i : K)) →
    (∀ j, TagRobust (m^s) (q j) (F j) (T j)) →
    multiEval L T ≠ 0 →
    (∏ j,q j) ≤ tagCount (fun p : Fin (n+1) → J => multiEval L (fun j i => (F j (p j) i : K)))

/-- The optimal exponent is exactly 2n+1, not just an upper bound.
Necessity is witnessed wholly over Q by integer-coordinate targets and demand one. -/
theorem arithmeticTransfer_iff (n : ℕ) (s : ℝ) : ArithmeticTransfer n s ↔ (2*n+1:ℕ) ≤ s := by
  classical
  constructor
  · intro h
    by_contra! hs
    obtain ⟨c,hpc,hc,hRob,hF,hT,hL,hAnn,hdet⟩ := multi_depth_lower_sharp n s hs
    let a : Fin n → Unit → ℚ := fun _ _ => 1
    let t : Fin n → Unit → Fin (c+1) → ℤ := fun j _ => depthT c n j.castSucc
    have ha : ∀ j, LinearIndependent ℚ (a j) := by
      intro j
      apply Fintype.linearIndependent_iff.mpr
      intro g hg i
      simpa [a] using hg
    have hcoord : ∀ (j : Fin n) i, (depthT c n j.castSucc i : ℚ) = ∑ k,a j k*(t j k i : ℚ) := by
      intro j i
      simp [a,t]
    have hm : 2 ≤ (c:ℝ)+1 := by exact_mod_cast (show 2 ≤ c+1 by omega)
    have hdim : (Fintype.card (Fin (c+1)):ℝ) ≤ (c:ℝ)+1 := by simp
    have hcount := h (Fin (c+1)) (Fin (c+1)) Unit ℚ (depthWitness c n) (fun j i => (depthT c n j i : ℚ))
       (depthF c n) (fun _ => 1) ((c:ℝ)+1) hm hdim hL hF a t ha (fun j _ => hT j.castSucc) hcoord hRob (by rw [hdet]; norm_num)
    simp only [Finset.prod_const_one] at hcount
    unfold tagCount at hcount
    have hpos := card_pos.mp hcount
    obtain ⟨f,hf⟩ := hpos
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hf
    exact hf (hAnn f)
  · intro hs ι J τ K _ _ _ _ _ L T F q m hm hI hL hF a t ha ht hcoord hRob hneq
    have hb : m^(2*n+1) ≤ m^s := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hs
    apply multi_arithmetic_robust_linear_cutoff n L T F q m (by linarith) hI hL hF a t ha ht hcoord
    · intro j l hl hn
      exact hRob j l (fun i => (hl i).trans hb) hn
    · exact hneq

#print axioms arithmeticTransfer_iff
end Nightfall.GLN.Optimal
