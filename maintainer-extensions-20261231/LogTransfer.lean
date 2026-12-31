import SharpTransfer
import Transfer7

namespace Nightfall.GLN
open Finset Fourier Kronecker
open scoped BigOperators
noncomputable section

/-- Sharpened general-field second cutoff: O(m^5 log m), no arithmetic
coordinate-model restriction. -/
def logCutoff (m : ℝ) : ℝ := 9*m^5*Real.log m

theorem dirichlet_parameter5log (m d : ℝ) (hm : 10 ≤ m) (hd : 0 ≤ d) (hdm : d ≤ m) :
 let k := ⌈4*m*Real.log m⌉₊
 let N := ⌈2*(m^4+1)⌉₊
 (k:ℝ)*((N:ℝ)-1) ≤ logCutoff m ∧ d*Real.log ((k:ℝ)*((N:ℝ)-1)+1) < (k:ℝ)*Real.log 9 := by
 dsimp
 let k : ℝ := (⌈4*m*Real.log m⌉₊ : ℕ)
 let N : ℝ := (⌈2*(m^4+1)⌉₊ : ℕ)
 change k*(N-1) ≤ logCutoff m ∧ d*Real.log (k*(N-1)+1) < k*Real.log 9
 have hm0 : 0 < m := by linarith
 have hlogm : 1 < Real.log m := (by linarith [Real.log_three_gt_d9] : 1<Real.log 3).trans_le (Real.log_le_log (by norm_num) (by linarith))
 have hlogm_le : Real.log m ≤ m := by linarith [Real.log_le_sub_one_of_pos hm0]
 have hm4 : 10000 ≤ m^4 := by calc
   (10000:ℝ)=10^4 := by norm_num
   _ ≤ m^4 := by gcongr
 have hm5 : 100000 ≤ m^5 := by calc
   (100000:ℝ)=10^5 := by norm_num
   _ ≤ m^5 := by gcongr
 have hprod0 : 10 ≤ m*Real.log m := by nlinarith [mul_nonneg (show 0≤m-10 by linarith) (show 0≤Real.log m-1 by linarith)]
 have hklo : 4*m*Real.log m ≤ k := Nat.le_ceil _
 have hkhi : k < 4*m*Real.log m+1 := Nat.ceil_lt_add_one (by positivity)
 have hNlo : 2*(m^4+1) ≤ N := Nat.le_ceil _
 have hNhi : N < 2*(m^4+1)+1 := Nat.ceil_lt_add_one (by positivity)
 have hk : k ≤ (41/10:ℝ)*m*Real.log m := by linarith
 have hn : N-1 ≤ (21/10:ℝ)*m^4 := by linarith
 have hk0 : 0 ≤ k := by positivity
 have hN0 : 0 ≤ N-1 := by linarith
 have hb : k*(N-1) ≤ 9*m^5*Real.log m := by
   calc
     _ ≤ ((41/10:ℝ)*m*Real.log m)*((21/10:ℝ)*m^4) := by gcongr
     _ = (861/100:ℝ)*m^5*Real.log m := by ring
     _ ≤ _ := by gcongr; norm_num
 have hplus : k*(N-1)+1 ≤ 10*m^5*Real.log m := by
   have hbig : 1 ≤ m^5*Real.log m := by nlinarith [mul_nonneg (show 0≤m^5-1 by linarith) (show 0≤Real.log m-1 by linarith)]
   linarith
 have h7 : 10*m^5*Real.log m ≤ m^7 := by
   calc
     _ ≤ 10*m^5*m := by gcongr
     _ = 10*m^6 := by ring
     _ ≤ m*m^6 := by gcongr
     _ = m^7 := by ring
 have hlog9 : 2 < Real.log 9 := by
   rw [show (9:ℝ)=3^2 by norm_num,Real.log_pow]
   norm_num
   linarith [Real.log_three_gt_d9]
 have hpos : 0 < k*(N-1)+1 := by linarith [mul_nonneg hk0 hN0]
 have hl0 : 0 ≤ Real.log (k*(N-1)+1) := Real.log_nonneg (by linarith [mul_nonneg hk0 hN0])
 refine ⟨hb,?_⟩
 calc
   d*Real.log (k*(N-1)+1) ≤ m*Real.log (k*(N-1)+1) := by gcongr
   _ ≤ m*Real.log (m^7) := by gcongr; exact hplus.trans h7
   _ = 7*m*Real.log m := by rw [Real.log_pow]; ring
   _ < 4*m*Real.log m*Real.log 9 := by
     have hh : 0 < m*Real.log m := by positivity
     nlinarith [mul_pos hh (show 0 < 4*Real.log 9-7 by linarith)]
   _ ≤ k*Real.log 9 := by gcongr


variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]

theorem rounds_of_hull5log (m : ℝ) (hm : 10 ≤ m)
    (hJ : (Fintype.card κ : ℝ) ≤ m)
    (G : Finset (κ → ℤ)) (U : κ → ℝ)
    (hU : Fourier.Hull (logCutoff m) G U) :
    let η := 1/(2*(m^4+1))
    ∀ r : ℝ, ∃ z : κ → ℤ, ∃ c : (κ → ℤ) → ℝ, ∀ j,
      |r*U j - (z j : ℝ) - ∑ g ∈ G, c g*(g j : ℝ)| ≤ η := by
  classical
  dsimp
  intro r
  let N : ℕ := ⌈2*(m^4+1)⌉₊
  let k : ℕ := ⌈4*m*Real.log m⌉₊
  let n : ℕ := k*(N-1)
  let η : ℝ := 1/(2*(m^4+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hm4 : 10000 ≤ m^4 := by
    calc
      (10000:ℝ) = 10^4 := by norm_num
      _ ≤ m^4 := by gcongr
  have hη' : η ≤ 1/6 := by
    dsimp [η]
    apply (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by positivity) (by norm_num)).2
    linarith
  have hNlo : 2*(m^4+1) ≤ (N:ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by linarith)
  have hNη : 1 ≤ (N:ℝ)*η := by
    dsimp [η]
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    simpa using hNlo
  have hncast : (n:ℝ) = (k:ℝ)*((N:ℝ)-1) := by
    dsimp [n]
    rw [Nat.cast_mul,Nat.cast_sub hN1,Nat.cast_one]
  obtain ⟨hn,hp⟩ := dirichlet_parameter5log m (Fintype.card κ : ℝ) hm (by positivity) hJ
  change (k:ℝ)*((N:ℝ)-1) ≤ logCutoff m at hn
  change (Fintype.card κ : ℝ)*Real.log ((k:ℝ)*((N:ℝ)-1)+1) < (k:ℝ)*Real.log 9 at hp
  rw [← hncast] at hn hp
  have hc : ((n+1:ℕ):ℝ)^Fintype.card κ < (9:ℝ)^k := by
    calc
      _ = Real.exp ((Fintype.card κ:ℝ)*Real.log ((n+1:ℕ):ℝ)) := by rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
      _ < Real.exp ((k:ℝ)*Real.log 9) := by apply Real.exp_lt_exp.mpr; exact_mod_cast hp
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hr : Fourier.Hull (n : ℝ) G (fun j => r*U j) :=
    (hU.comp (AddMonoidHom.mulLeft r)).mono hn
  obtain ⟨z, u, hu, huclose⟩ := Fourier.Hull.near_dirichlet N k η hr hη hη' hNη hc
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨z, c, fun j => by simpa [η, Fourier.ofInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using huclose j⟩

theorem tensor_asymmetric_reals5log
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → ℝ) (U : κ → ℝ) (m : ℝ)
    (hm : 10 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (logCutoff m) G U) :
    tensorPair L T U = 0 := by
  classical
  have hm2 : 2 ≤ m := by linarith
  let ε : ℝ := 1/(m^4+1/2)
  let η : ℝ := 1/(2*(m^4+1))
  obtain ⟨hη, hmargin, hsmall, hheight⟩ := margin_epsilon_conditions m hm2
  change 0 ≤ η at hη
  change 2*η < ε at hmargin
  obtain ⟨δ, hδ, hstep⟩ := exists_small_step U ε η hmargin
  exact asymmetric_reals_from_rounds L (F : Set (ι → ℤ)) G T U m ε η δ hm2 hη hδ hmargin hstep
    hI hJ hGc hL hF hG hzero (near_of_hull_reals _ _ _ hT) hsmall hheight
    (rounds_of_hull5log m hm hJ G U hU)

theorem tensor_asymmetric_field5log
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 10 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (logCutoff m) G U) :
    tensorPair L T U = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  let ST := univ.biUnion fun i => (b.repr (T i)).support
  let SU := univ.biUnion fun j => (b.repr (U j)).support
  have hcoef (a c : _) : tensorPair L (fun i => (b.repr (T i) a : K))
      (fun j => (b.repr (U j) c : K)) = 0 := by
    have hTa : Fourier.Hull (m^4) F (fun i => (b.repr (T i) a : ℝ)) := by
      exact (hT.comp (b.coord a).toAddMonoidHom).comp (Rat.castHom ℝ).toAddMonoidHom
    have hUc : Fourier.Hull (logCutoff m) G (fun j => (b.repr (U j) c : ℝ)) := by
      exact (hU.comp (b.coord c).toAddMonoidHom).comp (Rat.castHom ℝ).toAddMonoidHom
    have h₀ := tensor_asymmetric_reals5log L F G _ _ m hm hI hJ hGc hL hF hG hzero hTa hUc
    have hQ : tensorPair L (fun i => b.repr (T i) a) (fun j => b.repr (U j) c) = (0 : ℚ) := by
      have hcast : ((tensorPair L (fun i => b.repr (T i) a) (fun j => b.repr (U j) c) : ℚ) : ℝ) = 0 := by
        simpa only [tensorPair, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h₀
      exact_mod_cast hcast
    have hK := congrArg (fun q : ℚ => (q : K)) hQ
    simpa only [tensorPair, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using hK
  have hTexp : T = fun i => ∑ a ∈ ST, b a * (b.repr (T i) a : K) := by
    funext i
    conv_lhs => rw [← b.linearCombination_repr (T i), Finsupp.linearCombination_apply]
    rw [Finsupp.sum]
    symm
    have hs : (b.repr (T i)).support ⊆ ST :=
      subset_biUnion_of_mem (fun i => (b.repr (T i)).support) (mem_univ i)
    rw [Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Rat.smul_def, mul_comm]
    · intro a ha hna
      rw [Finsupp.notMem_support_iff.mp hna]
      simp
  have hUexp : U = fun j => ∑ c ∈ SU, b c * (b.repr (U j) c : K) := by
    funext j
    conv_lhs => rw [← b.linearCombination_repr (U j), Finsupp.linearCombination_apply]
    rw [Finsupp.sum]
    symm
    have hs : (b.repr (U j)).support ⊆ SU :=
      subset_biUnion_of_mem (fun j => (b.repr (U j)).support) (mem_univ j)
    rw [Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Rat.smul_def, mul_comm]
    · intro a ha hna
      rw [Finsupp.notMem_support_iff.mp hna]
      simp
  conv_lhs => rw [hTexp, hUexp]
  rw [tensorPair_lincomb_left]
  apply Finset.sum_eq_zero
  intro a ha
  rw [tensorPair_lincomb_right]
  have hsum : ∑ c ∈ SU, b c * tensorPair L (fun i => ((b.repr (T i)) a : K))
      (fun j => ((b.repr (U j)) c : K)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [hcoef a c, mul_zero]
  rw [hsum, mul_zero]

theorem tensor_asymmetric_cardinality_free5log
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 10 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (logCutoff m) G U) :
    tensorPair L T U = 0 := by
  obtain ⟨G₀,hsub,hcard,hHull⟩ := compress_hull (K := K) G
  exact tensor_asymmetric_field5log L F G₀ T U m hm hI hJ
    ((Nat.cast_le.mpr hcard).trans hJ) hL hF
    (fun g hg => hG g (hsub hg))
    (fun f hf g hg => hzero f hf g (hsub hg)) hT ((hHull _ _).mp hU)

theorem hull_tensor_asymmetric_cardinality_free5log
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (D : Finset (ι × κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 10 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hD : ∀ f ∈ F, ∀ g ∈ G, (fun p : ι × κ => f p.1 * g p.2) ∈ D)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (logCutoff m) G U) :
    Fourier.Hull m D (fun p => T p.1 * U p.2) := by
  classical
  intro L hL hAnn
  let L' : ι → κ → ℤ := fun i j => L (i,j)
  have hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L' f (fun j => (g j : ℝ)) = 0 := by
    intro f hf g hg
    have h₀ := hAnn _ (hD f hf g hg)
    have h₁ : (∑ p : ι × κ, (L p : ℝ) * ((f p.1 : ℝ) * (g p.2 : ℝ))) = 0 := by
      exact_mod_cast h₀
    rw [Fintype.sum_prod_type] at h₁
    unfold realPair L'
    simpa only [mul_assoc] using h₁
  have ht := tensor_asymmetric_cardinality_free5log L' F G T U m hm hI hJ (fun i j => hL (i,j))
    hF hG hzero hT hU
  rw [Fintype.sum_prod_type]
  unfold tensorPair L' at ht
  simpa only [mul_assoc] using ht

theorem near_kronecker_asymmetric_cardinality_free5log :
    ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      10 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^4) F T → NearMatrix (logCutoff m) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by
  classical
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 bF bF' hG hT hT'
  have a := (nearMatrix_iff_hull (.refl _)).1 hT
  have b := (nearMatrix_iff_hull (.refl _)).1 hT'
  refine (nearMatrix_iff_hull (Equiv.prodProdProdComm α β α' β')).2 ?_
  refine hull_tensor_asymmetric_cardinality_free5log
    (F.image fun f (i : α × β) => f i.1 i.2)
    (F'.image fun f (i : α' × β') => f i.1 i.2)
    (G.image fun g (p : (α × β) × (α' × β')) => g (p.1.1,p.2.1) (p.1.2,p.2.2))
    (fun i => T i.1 i.2) (fun i => T' i.1 i.2) m hm h1 h2
    ?_ ?_ ?_ a b
  · exact Finset.forall_mem_image.2 fun f hf i => bF f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf i => bF' f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩


#print axioms dirichlet_parameter5log
#print axioms rounds_of_hull5log
#print axioms tensor_asymmetric_field5log
#print axioms near_kronecker_asymmetric_cardinality_free5log
end
end Nightfall.GLN
