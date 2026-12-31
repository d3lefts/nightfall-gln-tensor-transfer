module
public import DirichletKernel
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Fourier
open Finset Real
open scoped BigOperators
abbrev DI (N k : ℕ) := Fin (k*(N-1)+1)
def dc (N k : ℕ) (j : DI N k) : ℕ := (dirichletPoly N k).coeff j.val
def dl {N k : ℕ} (p : DI N k × DI N k) : ℤ := (p.1.val : ℤ) - (p.2.val : ℤ)
def dk (N k : ℕ) (x : ℝ) : ℂ :=
    ∑ p : DI N k × DI N k, ((dc N k p.1 * dc N k p.2 : ℕ) : ℂ) *
      expTwoPiI₂ (dl p * x)

lemma norm_dln {N k : ℕ} (p : DI N k × DI N k) : |(dl p : ℝ)| ≤ (k*(N-1):ℕ) := by
  have ha := p.1.isLt
  have hb := p.2.isLt
  have h : |dl p| ≤ (k*(N-1):ℕ) := by
    simp only [dl, abs_le]
    omega
  exact_mod_cast h

lemma dk_factor (N k : ℕ) (x : ℝ) :
    dk N k x = (∑ j ∈ range N, (expTwoPiI₂ x)^j)^k *
       (∑ j ∈ range N, (expTwoPiI₂ (-x))^j)^k := by
  rw [← dirichlet_eval N k, ← dirichlet_eval N k]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((dirichletPoly N k).coeff j : ℂ) * (expTwoPiI₂ x)^j),
      ← Fin.sum_univ_eq_sum_range (fun j => ((dirichletPoly N k).coeff j : ℂ) * (expTwoPiI₂ (-x))^j)]
  rw [sum_mul]
  simp only [mul_sum]
  unfold dk
  rw [Fintype.sum_prod_type]
  congr 1
  funext a
  apply Finset.sum_congr rfl
  intro b hb
  simp only [dc,dl,Nat.cast_mul,Int.cast_sub,Int.cast_natCast,← expTwoPiI_pow₂]
  rw [show ((a.val:ℝ)-(b.val:ℝ))*x = a.val*x+b.val*(-x) by ring,expTwoPiI_add₁₁]
  rw [expTwoPiI_pow₂ x a.val, expTwoPiI_pow₂ (-x) b.val]
  ring

lemma wave_neg_conj (x : ℝ) : expTwoPiI₂ (-x) = (starRingEnd ℂ) (expTwoPiI₂ x) := by
  rw [expTwoPiI₂,expTwoPiI₂,← Complex.exp_conj]
  push_cast
  simp [map_ofNat]

lemma norm_sum_wave_neg (N : ℕ) (x : ℝ) :
    ‖∑ j ∈ range N, (expTwoPiI₂ (-x))^j‖ = ‖∑ j ∈ range N, (expTwoPiI₂ x)^j‖ := by
  simp_rw [wave_neg_conj,← map_pow,← map_sum,Complex.norm_conj]

lemma norm_dk_eq (N k : ℕ) (x : ℝ) :
    ‖dk N k x‖ = ‖∑ j ∈ range N, (expTwoPiI₂ x)^j‖ ^ (2*k) := by
  rw [dk_factor,norm_mul,norm_pow,norm_pow,norm_sum_wave_neg,← pow_add]
  congr 1
  omega

lemma norm_dk_le (N k : ℕ) (x : ℝ) : ‖dk N k x‖ ≤ (N:ℝ)^(2*k) := by
  rw [norm_dk_eq]
  gcongr
  exact norm_dirichlet_le N x

lemma norm_dk_far (N k : ℕ) (η x : ℝ) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hN : 1 ≤ (N:ℝ)*η) (hx : η ≤ |x - round x|) :
    ‖dk N k x‖ ≤ (N:ℝ)^(2*k) * (1/9:ℝ)^k := by
  rw [norm_dk_eq]
  calc
    _ ≤ ((N:ℝ)/3)^(2*k) := by gcongr; exact norm_dirichlet_far N η x hη hη' hN hx
    _ = _ := by rw [pow_mul,div_pow,div_pow,show (3:ℝ)^2=9 by norm_num,show (1/9:ℝ)^k=1/9^k by rw [div_pow,one_pow],← pow_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def dw (N k : ℕ) (a : ι → DI N k × DI N k) : ℕ :=
    ∏ i, dc N k (a i).1 * dc N k (a i).2

lemma expansion_dk (N k : ℕ) (x : ι → ℝ) :
    (∑ a : ι → DI N k × DI N k, (dw N k a : ℂ) * expTwoPiI₂ (∑ i, dl (a i) * x i)) =
      ∏ i, dk N k (x i) := by
  classical
  simp only [dk,prod_univ_sum]
  simp
  apply Finset.sum_congr rfl
  intro a ha
  simp only [dw,Nat.cast_prod,Nat.cast_mul,expTwoPiI_sum₄,← prod_mul_distrib]

lemma sum_diag_lower (N k : ℕ) (F : Finset (ι → ℤ)) :
    (∑ j : DI N k, dc N k j ^ 2) ^ Fintype.card ι ≤
      ∑ a : ι → DI N k × DI N k with ∀ f ∈ F, ∑ i, dl (a i) * f i = 0, dw N k a := by
  classical
  let e : (ι → DI N k) ↪ (ι → DI N k × DI N k) :=
    ⟨fun a i => (a i,a i), fun a b h => funext fun i => congrArg Prod.fst (congrFun h i)⟩
  have hs : (univ.map e : Finset (ι → DI N k × DI N k)) ⊆
      univ.filter (fun a => ∀ f ∈ F, ∑ i, dl (a i) * f i = 0) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_map.mp ha
    simp only [mem_filter,mem_univ,true_and]
    intro f hf
    change ∑ i, ((b i).val - (b i).val : ℤ) * f i = 0
    simp
  have hsum := sum_le_sum_of_subset_of_nonneg (f := dw N k) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at hsum
  calc
    _ = ∏ _i : ι, ∑ j : DI N k, dc N k j ^ 2 := by simp
    _ = ∑ a : ι → DI N k, dw N k (e a) := by
      rw [prod_univ_sum]
      simp only [Fintype.piFinset_univ]
      apply sum_congr rfl
      intro a ha
      change (∏ i, dc N k (a i)^2) = ∏ i, dc N k (a i)*dc N k (a i)
      simp [pow_two]
    _ ≤ _ := hsum

lemma prod_dk_far (N k : ℕ) (η : ℝ) (x : ι → ℝ) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hN : 1 ≤ (N:ℝ)*η) (i : ι) (hi : η ≤ |x i - round (x i)|) :
    ‖∏ j, dk N k (x j)‖ ≤ (((N:ℝ)^(2*k))^Fintype.card ι) * (1/9:ℝ)^k := by
  classical
  rw [norm_prod]
  calc
    _ ≤ ∏ j : ι, (N:ℝ)^(2*k) * (if j=i then (1/9:ℝ)^k else 1) := by
      apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      intro j _
      by_cases h : j=i
      · subst j; simpa using norm_dk_far N k η (x i) hη hη' hN hi
      · simpa [h] using norm_dk_le N k (x j)
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ]
      simp

lemma Hull.near_dirichlet {x : ι → ℝ} {F : Finset (ι → ℤ)} (N k : ℕ) (η : ℝ)
    (h : Hull (k*(N-1):ℕ) F x) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hN : 1 ≤ (N:ℝ)*η)
    (hcut : ((k*(N-1)+1:ℕ):ℝ)^Fintype.card ι < (9:ℝ)^k) :
    ∃ Z : ι → ℤ, Near η F (x - ofInt ℝ Z) := by
  classical
  by_contra! hZ
  let R : ℝ := (N:ℝ)^(2*k)
  let c : ℝ := ∑ j : DI N k, (dc N k j : ℝ)^2
  let n := k*(N-1)+1
  let B : ℝ := R^Fintype.card ι * (1/9:ℝ)^k
  have key := norm_mean_le (F := F) (univ : Finset (ι → DI N k × DI N k))
    (fun a => (dw N k a : ℂ)*expTwoPiI₂ (-∑ i, (dl (a i):ℝ)*x i))
    (fun a i => dl (a i)) (B := B) fun u hu => by
      obtain ⟨i, hi⟩ : ∃ i, η < |x i-u i-round (x i-u i)| := by
        by_contra! hround
        exact hZ (fun i => round (x i-u i)) ⟨u,hu,fun i => by simpa [sub_right_comm] using hround i⟩
      have he : (∑ a : ι → DI N k × DI N k,
        (dw N k a : ℂ)*expTwoPiI₂ (-∑ i, (dl (a i):ℝ)*x i)*expTwoPiI₂ (∑ i, (dl (a i):ℝ)*u i)) =
          ∏ i, dk N k (u i-x i) := by
        rw [← expansion_dk]
        apply sum_congr rfl
        intro a ha
        rw [mul_assoc,← expTwoPiI_add₁₁]
        congr 2
        simp_rw [mul_sub,sum_sub_distrib]
        ring
      -- Swap the sign of the argument: the norm of the powered kernel is even.
      rw [he]
      have hh : ‖∏ i, dk N k (u i-x i)‖ = ‖∏ i, dk N k (x i-u i)‖ := by
        simp only [norm_prod,norm_dk_eq]
        apply prod_congr rfl
        intro j hj
        rw [show u j-x j = -(x j-u j) by ring,norm_sum_wave_neg]
      rw [hh]
      exact prod_dk_far N k η (fun j => x j-u j) hη hη' hN i hi.le
  rw [sum_congr rfl (g := fun a => (dw N k a : ℂ)) fun a ha => by
    rw [h (fun i => dl (a i)) (fun i => (norm_dln (a i))) (mem_filter.mp ha).2]
    simp, ← Nat.cast_sum,Complex.norm_natCast] at key
  have hdiag := sum_diag_lower N k F
  have hc : c^Fintype.card ι ≤ B := by
    refine le_trans ?_ key
    dsimp [c]
    exact_mod_cast hdiag
  have hcentral : R ≤ (n:ℝ)*c := by
    dsimp [R,n,c,dc]
    rw [Fin.sum_univ_eq_sum_range (fun j => ((dirichletPoly N k).coeff j : ℝ)^2)]
    exact dirichlet_central N k
  have hRpos : 0 < R := by
    dsimp [R]
    have hn : 0 < (N:ℝ) := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hη.le]
    positivity
  have hNpos : 0 < (n:ℝ)^Fintype.card ι := by dsimp [n]; positivity
  have hp : (n:ℝ)^Fintype.card ι * (1/9:ℝ)^k < 1 := by
    rw [div_pow,one_pow,mul_one_div]
    exact (div_lt_one (by positivity)).2 hcut
  have hbad : R^Fintype.card ι < R^Fintype.card ι := calc
    R^Fintype.card ι ≤ ((n:ℝ)*c)^Fintype.card ι := by gcongr
    _ = (n:ℝ)^Fintype.card ι * c^Fintype.card ι := by rw [mul_pow]
    _ ≤ (n:ℝ)^Fintype.card ι * B := by gcongr
    _ = R^Fintype.card ι * ((n:ℝ)^Fintype.card ι*(1/9:ℝ)^k) := by dsimp [B]; ring
    _ < R^Fintype.card ι := by simpa using mul_lt_mul_of_pos_left hp (pow_pos hRpos _)
  exact (lt_irrefl _ hbad)

#print axioms Hull.near_dirichlet
end Nightfall.GLN.Fourier
