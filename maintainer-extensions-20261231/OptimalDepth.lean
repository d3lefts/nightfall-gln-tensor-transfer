import OptimalCubic
open Finset
open scoped BigOperators
namespace Nightfall.GLN.Optimal
open Robust

/-- With n tail factors, the integer contraction can realize any monomial c^e
for e≤2n+1, although each output test entry has magnitude at most c. -/
def rowWeight (c : ℕ) : (n : ℕ) → ℕ → (Fin n → Fin (c+1)) → ℤ
| 0, e, _ => (c:ℤ)^e
| n+1, e, p => if 2 ≤ e then
    if p 0 = Fin.last c then 0 else rowWeight c n (e-2) (Fin.tail p)
  else
    if p 0 = Fin.last c then rowWeight c n e (Fin.tail p) else 0

theorem rowWeight_bound (c : ℕ) (hc : 1 ≤ c) (n e : ℕ) (he : e ≤ 2*n+1)
    (p : Fin n → Fin (c+1)) : |rowWeight c n e p| ≤ (c:ℤ) := by
  induction n generalizing e with
  | zero =>
    have he' : e=0 ∨ e=1 := by omega
    rcases he' with rfl|rfl <;> simp [rowWeight] <;> omega
  | succ n ih =>
    simp only [rowWeight]
    split_ifs with h hlast hlast
    · simp
    · exact ih (e-2) (by omega) (Fin.tail p)
    · exact ih e (by omega) (Fin.tail p)
    · simp

theorem second_sum_live (c : ℕ) : (∑ j : Fin (c+1), if j = Fin.last c then 0 else second c j) = (c:ℤ)^2 := by
  rw [Fin.sum_univ_castSucc]
  simp [second,Fin.castSucc_ne_last,pow_two]

theorem second_sum_last (c : ℕ) : (∑ j : Fin (c+1), if j = Fin.last c then second c j else 0) = 1 := by
  simp [second,Finset.sum_ite_eq']

theorem rowWeight_contract (c n e : ℕ) :
    (∑ p : Fin n → Fin (c+1), rowWeight c n e p * ∏ j, second c (p j)) = (c:ℤ)^e := by
  classical
  induction n generalizing e with
  | zero => simp [rowWeight]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin (c+1))).sum_comp (fun p => rowWeight c (n+1) e p * ∏ j,second c (p j)), Fintype.sum_prod_type]
    by_cases he : 2 ≤ e
    · have hsum : (∑ i : Fin (c+1), ∑ p : Fin n → Fin (c+1), rowWeight c (n+1) e (Fin.cons i p) * ∏ j,second c (Fin.cons (α:=fun _ => Fin (c+1)) i p j)) =
          (∑ i : Fin (c+1), if i=Fin.last c then 0 else second c i)*(∑ p : Fin n→ Fin (c+1), rowWeight c n (e-2) p*∏ j,second c (p j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        simp only [rowWeight,he,ite_true,Fin.cons_zero,Fin.tail_cons,Fin.prod_univ_succ,Fin.cons_succ]
        split_ifs <;> ring
      change (∑ i : Fin (c+1), ∑ p : Fin n→Fin (c+1), rowWeight c (n+1) e (Fin.cons i p) * ∏ j, second c (Fin.cons (α:=fun _ => Fin (c+1)) i p j)) = _
      rw [hsum,second_sum_live,ih,← pow_add]
      congr 1
      omega
    · have hsum : (∑ i : Fin (c+1), ∑ p : Fin n → Fin (c+1), rowWeight c (n+1) e (Fin.cons i p) * ∏ j,second c (Fin.cons (α:=fun _ => Fin (c+1)) i p j)) =
          (∑ i : Fin (c+1), if i=Fin.last c then second c i else 0)*(∑ p : Fin n→ Fin (c+1), rowWeight c n e p*∏ j,second c (p j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        simp only [rowWeight,he,ite_false,Fin.cons_zero,Fin.tail_cons,Fin.prod_univ_succ,Fin.cons_succ]
        split_ifs <;> ring
      change (∑ i : Fin (c+1), ∑ p : Fin n→Fin (c+1), rowWeight c (n+1) e (Fin.cons i p) * ∏ j, second c (Fin.cons (α:=fun _ => Fin (c+1)) i p j)) = _
      rw [hsum,second_sum_last,ih,one_mul]

/-- The padded chain, with p nonzero rows and all remaining tags zero. -/
def paddedChain (c p : ℕ) (r j : Fin (c+1)) : ℤ :=
  if r.val < p then (if j=r then 1 else 0) - (c:ℤ)*(if j=r+1 then 1 else 0) else 0

def pinnedTarget (c p : ℕ) (i : Fin (c+1)) : ℤ := if i.val=p then 1 else 0

def depthWitness (c n : ℕ) (p : Fin (n+1) → Fin (c+1)) : ℤ :=
  if (p 0).val ≤ 2*n+1 then rowWeight c n (2*n+1-(p 0).val) (Fin.tail p) else 0

theorem paddedChain_pair (c p : ℕ) (r : Fin (c+1)) (l : Fin (c+1) → ℤ) (hr : r.val < p) :
    (∑ j, l j * paddedChain c p r j) = l r-(c:ℤ)*l (r+1) := by
  classical
  simp only [paddedChain,hr,ite_true,mul_sub,Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (c+1), l j * (if j=r then 1 else 0 : ℤ)) = l r := by simp [mul_ite]
  have h2 : (∑ j : Fin (c+1), l j*((c:ℤ)*(if j=r+1 then 1 else 0))) = (c:ℤ)*l (r+1) := by
    calc
      _ = ∑ j : Fin (c+1), (c:ℤ)*(l j*(if j=r+1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [← Finset.mul_sum]; simp [mul_ite]
  rw [h1,h2]

theorem paddedChain_bound (c p : ℕ) (hc : 1≤c) (r : Fin (c+1)) : Bounded (c+1:ℝ) (paddedChain c p r) := by
  intro j
  unfold paddedChain
  split_ifs <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

theorem depthWitness_bound (c n : ℕ) (hc : 1≤c) (p : Fin (n+1) → Fin (c+1)) :
    |(depthWitness c n p : ℝ)| ≤ (c:ℝ)+1 := by
  unfold depthWitness
  split_ifs with hp
  · have h := rowWeight_bound c hc n (2*n+1-(p 0).val) (by omega) (Fin.tail p)
    have h' : |(rowWeight c n (2*n+1-(p 0).val) (Fin.tail p) : ℝ)| ≤ c := by exact_mod_cast h
    linarith
  · simp; positivity

theorem depth_headTest (c n : ℕ) (i : Fin (c+1)) :
    headTest (depthWitness c n) (fun _ => second c) i = if i.val≤2*n+1 then (c:ℤ)^(2*n+1-i.val) else 0 := by
  classical
  unfold headTest depthWitness
  simp only [Fin.cons_zero,Fin.tail_cons]
  split_ifs with h
  · exact rowWeight_contract c n _
  · simp

theorem next_val (c : ℕ) (hc : 1 ≤ c) (r : Fin (c+1)) (hr : r.val < c) : (r+1).val = r.val+1 := by
  rw [Fin.val_add]
  have hmod : (1 : Fin (c+1)).val = 1 := by simp [Nat.mod_eq_of_lt (show 1<c+1 by omega)]
  rw [hmod,Nat.mod_eq_of_lt (by omega)]

theorem padded_annihilator (c p : ℕ) (hc : 1 ≤ c) (hpc : p ≤ c) (l : Fin (c+1) → ℤ)
    (ha : ∀ r, ∑ j,l j*paddedChain c p r j = 0) :
    l 0 = (c:ℤ)^p*l ⟨p,by omega⟩ := by
  have hstep (r : ℕ) (hr : r<p) : l ⟨r,by omega⟩ = (c:ℤ)*l ⟨r+1,by omega⟩ := by
    let i : Fin (c+1) := ⟨r,by omega⟩
    have hh := ha i
    rw [paddedChain_pair c p i l (by exact hr)] at hh
    have he : i+1=⟨r+1,by omega⟩ := Fin.ext (next_val c hc i (by exact hr.trans_le hpc))
    rw [he] at hh
    exact sub_eq_zero.mp hh
  have hrec (r : ℕ) (hr : r≤p) : l 0 = (c:ℤ)^r*l ⟨r,by omega⟩ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ih (by omega)]
      rw [hstep r (by omega),pow_succ]
      ring
  exact hrec p le_rfl

theorem pinned_pair (c p : ℕ) (hp : p≤c) (l : Fin (c+1) → ℤ) :
    pair l (fun i => (pinnedTarget c p i : ℚ)) = (l ⟨p,by omega⟩:ℚ) := by
  classical
  unfold pair pinnedTarget
  have he (i : Fin (c+1)) : i.val=p ↔ i=(⟨p,by omega⟩ : Fin (c+1)) := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; subst i; rfl
  simp [he,mul_ite]

theorem paddedChain_robust_one (c p : ℕ) (hc : 1≤c) (hpc : p≤c) (H : ℝ) (hH : H < (c:ℝ)^p) :
    TagRobust H 1 (paddedChain c p) (fun i => (pinnedTarget c p i : ℚ)) := by
  classical
  intro l hl hneq
  unfold tagCount
  by_contra! hcount
  have ha (r : Fin (c+1)) : ∑ j,l j*paddedChain c p r j = 0 := by
    by_contra hn
    have hn' : ((∑ j,l j*paddedChain c p r j : ℤ):ℚ) ≠ 0 := by exact_mod_cast hn
    apply not_le_of_gt hcount
    apply card_pos.mpr
    refine ⟨r,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa [pair] using hn'
  have hrec := padded_annihilator c p hc hpc l ha
  rw [pinned_pair c p hpc] at hneq
  have hne : l ⟨p,by omega⟩ ≠ 0 := by exact_mod_cast hneq
  have habs : 1 ≤ |(l ⟨p,by omega⟩ : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hrecR : (l 0 : ℝ) = (c:ℝ)^p*(l ⟨p,by omega⟩ : ℝ) := by exact_mod_cast hrec
  have hp0 : 0 ≤ (c:ℝ)^p := by positivity
  have hbound := hl 0
  rw [hrecR,abs_mul,abs_of_nonneg hp0] at hbound
  exact (not_le_of_gt hH) ((by simpa using mul_le_mul_of_nonneg_left habs hp0 : (c:ℝ)^p ≤ (c:ℝ)^p*|(l ⟨p,by omega⟩:ℝ)|).trans hbound)

def depthF (c n : ℕ) (j : Fin (n+1)) (r i : Fin (c+1)) : ℤ :=
  if j=0 then paddedChain c (2*n+1) r i else second c i

def depthT (c n : ℕ) (j : Fin (n+1)) (i : Fin (c+1)) : ℤ :=
  if j=0 then pinnedTarget c (2*n+1) i else second c i

theorem depthF_bound (c n : ℕ) (hc : 1≤c) (j : Fin (n+1)) (r : Fin (c+1)) :
    Bounded ((c:ℝ)+1) (depthF c n j r) := by
  by_cases h : j=0
  · intro i; simpa [depthF,h] using paddedChain_bound c (2*n+1) hc r i
  · intro i; simpa [depthF,h] using second_bound c i

theorem depthT_bound (c n : ℕ) (j : Fin (n+1)) : Bounded ((c:ℝ)+1) (depthT c n j) := by
  intro i
  unfold depthT pinnedTarget second
  split_ifs <;> simp <;> positivity

theorem depthRobust (c n : ℕ) (hc : 1≤c) (hpc : 2*n+1≤c) (H : ℝ) (hH : H < (c:ℝ)^(2*n+1)) :
    ∀ j : Fin (n+1), TagRobust H 1 (depthF c n j) (fun i => (depthT c n j i : ℚ)) := by
  classical
  intro j
  by_cases hj : j=0
  · have hF : depthF c n j = paddedChain c (2*n+1) := by funext r i; simp [depthF,hj]
    rw [hF]
    simpa [depthT,hj] using paddedChain_robust_one c (2*n+1) hc hpc H hH
  · intro l hl hn
    have hneq (r : Fin (c+1)) : pair l (fun i => (depthF c n j r i : ℚ)) ≠ 0 := by simpa [depthF,depthT,hj] using hn
    unfold tagCount
    apply card_pos.mpr
    refine ⟨0,?_⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact hneq 0

theorem depth_detects (c n : ℕ) (hpc : 2*n+1 ≤ c) :
    multiEval (depthWitness c n) (fun j i => (depthT c n j i : ℚ)) = 1 := by
  classical
  have he : (fun j i => (depthT c n j i : ℚ)) = Fin.cons (fun i => (pinnedTarget c (2*n+1) i : ℚ)) (fun _ : Fin n => fun i => (second c i : ℚ)) := by
    funext j i
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [depthT]
  rw [he,headEvaluation,pinned_pair c (2*n+1) hpc,depth_headTest]
  simp

theorem depth_annihilates (c n : ℕ) (hc : 1≤c) (hpc : 2*n+1 ≤ c) (f : Fin (n+1) → Fin (c+1)) :
    multiEval (depthWitness c n) (fun j i => (depthF c n j (f j) i : ℚ)) = 0 := by
  classical
  have he : (fun j i => (depthF c n j (f j) i : ℚ)) = Fin.cons (fun i => (paddedChain c (2*n+1) (f 0) i : ℚ)) (fun _ : Fin n => fun i => (second c i : ℚ)) := by
    funext j i
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [depthF]
  rw [he,headEvaluation]
  let l := headTest (depthWitness c n) (fun _ => second c)
  by_cases hr : (f 0).val < 2*n+1
  · have hh := paddedChain_pair c (2*n+1) (f 0) l hr
    have hz : l (f 0)-(c:ℤ)*l (f 0+1) = 0 := by
      dsimp [l]
      rw [depth_headTest,depth_headTest,next_val c hc (f 0) (hr.trans_le hpc)]
      simp only [if_pos (show (f 0).val ≤ 2*n+1 by omega),if_pos (show (f 0).val+1 ≤ 2*n+1 by omega)]
      rw [show 2*n+1-(f 0).val = (2*n+1-((f 0).val+1))+1 by omega,pow_succ]
      ring
    rw [hz] at hh
    simpa [pair,l] using (show ((∑ j,l j*paddedChain c (2*n+1) (f 0) j : ℤ):ℚ)=0 from by rw [hh]; simp)
  · simp [pair,paddedChain,hr]

/-- Sharpness for every arity: all factors integral, each factor demand one,
and every local cutoff below exponent 2n+1 is inadequate for n+1 factors. -/
theorem multi_depth_lower_sharp (n : ℕ) (p : ℝ) (hp : p < (2*n+1:ℕ)) :
    ∃ c : ℕ, 2*n+1 ≤ c ∧ 1≤c ∧
      (∀ j, TagRobust (((c:ℝ)+1)^p) 1 (depthF c n j) (fun i => (depthT c n j i : ℚ))) ∧
      (∀ j r, Bounded ((c:ℝ)+1) (depthF c n j r)) ∧
      (∀ j, Bounded ((c:ℝ)+1) (depthT c n j)) ∧
      (∀ p, |(depthWitness c n p : ℝ)| ≤ (c:ℝ)+1) ∧
      (∀ f : Fin (n+1) → Fin (c+1), multiEval (depthWitness c n) (fun j i => (depthF c n j (f j) i : ℚ)) = 0) ∧
      multiEval (depthWitness c n) (fun j i => (depthT c n j i : ℚ)) = 1 := by
  obtain ⟨c,hpc,hc,hH⟩ := subpower_threshold (2*n+1) (2*n+1) p hp
  exact ⟨c,hpc,hc,depthRobust c n hc hpc _ hH,depthF_bound c n hc,depthT_bound c n,depthWitness_bound c n hc,depth_annihilates c n hc hpc,depth_detects c n hpc⟩

#print axioms rowWeight_contract
#print axioms depthWitness_bound
#print axioms depth_headTest
#print axioms padded_annihilator
#print axioms paddedChain_robust_one
#print axioms multi_depth_lower_sharp
end Nightfall.GLN.Optimal
