module
public import DirichletApprox
public import DirichletParameters
public import SmallDimension
public import Compression
@[expose] public section
noncomputable section
namespace Nightfall.GLN
open Finset Fourier Kronecker
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]

theorem rounds_of_hull7 (m : ℝ) (hm : 3 ≤ m)
    (hJ : (Fintype.card κ : ℝ) ≤ m)
    (G : Finset (κ → ℤ)) (U : κ → ℝ)
    (hU : Fourier.Hull (m^7) G U) :
    let η := 1/(2*(m^4+1))
    ∀ r : ℝ, ∃ z : κ → ℤ, ∃ c : (κ → ℤ) → ℝ, ∀ j,
      |r*U j - (z j : ℝ) - ∑ g ∈ G, c g*(g j : ℝ)| ≤ η := by
  classical
  dsimp
  intro r
  let N : ℕ := ⌈2*(m^4+1)⌉₊
  let k : ℕ := ⌈(6/5:ℝ)*m^2⌉₊
  let n : ℕ := k*(N-1)
  let η : ℝ := 1/(2*(m^4+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hm4 : 81 ≤ m^4 := by
    calc
      (81:ℝ) = 3^4 := by norm_num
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
  obtain ⟨hn,hp⟩ := dirichlet_parameter7 m (Fintype.card κ : ℝ) hm (by positivity) hJ
  change (k:ℝ)*((N:ℝ)-1) ≤ m^7 at hn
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

theorem tensor_asymmetric_reals7
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → ℝ) (U : κ → ℝ) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^7) G U) :
    tensorPair L T U = 0 := by
  classical
  by_cases hm3 : 3 ≤ m
  · let ε : ℝ := 1/(m^4+1/2)
    let η : ℝ := 1/(2*(m^4+1))
    obtain ⟨hη, hmargin, hsmall, hheight⟩ := margin_epsilon_conditions m hm
    change 0 ≤ η at hη
    change 2*η < ε at hmargin
    obtain ⟨δ, hδ, hstep⟩ := exists_small_step U ε η hmargin
    exact asymmetric_reals_from_rounds L (F : Set (ι → ℤ)) G T U m ε η δ hm hη hδ hmargin hstep
      hI hJ hGc hL hF hG hzero (near_of_hull_reals _ _ _ hT) hsmall hheight
      (rounds_of_hull7 m hm3 hJ G U hU)
  have hd : Fintype.card κ ≤ 2 := by
    have hh : (Fintype.card κ : ℝ) < 3 := lt_of_le_of_lt hJ (lt_of_not_ge hm3)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)
  let v : κ → ℝ := fun j => ∑ i, (L i j : ℝ)*T i
  have hvsum (U' : κ → ℝ) : ∑ j, v j*U' j = tensorPair L T U' := by
    simp only [v,Finset.sum_mul,tensorPair]
    rw [Finset.sum_comm]
  have hv (g : κ → ℤ) (hg : g ∈ G) : ∑ j, v j*(g j : ℝ) = 0 := by
    have hcon : ∀ i, |(contract L g i : ℝ)| ≤ m^4 := by
      intro i
      simp only [contract,Int.cast_sum,Int.cast_mul]
      calc
        _ ≤ (Fintype.card κ : ℝ)*(m*m) := finite_sum_abs_le _ _ fun j => by
          rw [abs_mul]
          gcongr
          · exact hL i j
          · exact hG g hg j
        _ ≤ m*(m*m) := by gcongr
        _ ≤ m^4 := by nlinarith [mul_nonneg (show 0≤m^3 by positivity) (show 0≤m-1 by linarith)]
    have hann : ∀ f ∈ F, ∑ i, contract L g i*f i = 0 := by
      intro f hf
      have hh : pair (contract L g) (fun i => (f i:ℝ)) = 0 := by
        rw [pair_contract_eq_tensorPair]
        exact hzero f hf g hg
      change ∑ i, (contract L g i:ℝ)*(f i:ℝ)=0 at hh
      exact_mod_cast hh
    have hb := hT (contract L g) hcon hann
    change pair (contract L g) T = 0 at hb
    rw [pair_contract_eq_tensorPair] at hb
    exact (hvsum (fun j => (g j:ℝ))).trans hb
  have hfinal := Fourier.hull_small_dimension G U v m hm hd hG hU hv
  exact (hvsum U).symm.trans hfinal

theorem tensor_asymmetric_field7
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^7) G U) :
    tensorPair L T U = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  let ST := univ.biUnion fun i => (b.repr (T i)).support
  let SU := univ.biUnion fun j => (b.repr (U j)).support
  have hcoef (a c : _) : tensorPair L (fun i => (b.repr (T i) a : K))
      (fun j => (b.repr (U j) c : K)) = 0 := by
    have hTa : Fourier.Hull (m^4) F (fun i => (b.repr (T i) a : ℝ)) := by
      exact (hT.comp (b.coord a).toAddMonoidHom).comp (Rat.castHom ℝ).toAddMonoidHom
    have hUc : Fourier.Hull (m^7) G (fun j => (b.repr (U j) c : ℝ)) := by
      exact (hU.comp (b.coord c).toAddMonoidHom).comp (Rat.castHom ℝ).toAddMonoidHom
    have h₀ := tensor_asymmetric_reals7 L F G _ _ m hm hI hJ hGc hL hF hG hzero hTa hUc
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

theorem tensor_asymmetric_cardinality_free7
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^7) G U) :
    tensorPair L T U = 0 := by
  obtain ⟨G₀,hsub,hcard,hHull⟩ := compress_hull (K := K) G
  exact tensor_asymmetric_field7 L F G₀ T U m hm hI hJ
    ((Nat.cast_le.mpr hcard).trans hJ) hL hF
    (fun g hg => hG g (hsub hg))
    (fun f hf g hg => hzero f hf g (hsub hg)) hT ((hHull _ _).mp hU)

theorem hull_tensor_asymmetric_cardinality_free7
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (D : Finset (ι × κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hD : ∀ f ∈ F, ∀ g ∈ G, (fun p : ι × κ => f p.1 * g p.2) ∈ D)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^7) G U) :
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
  have ht := tensor_asymmetric_cardinality_free7 L' F G T U m hm hI hJ (fun i j => hL (i,j))
    hF hG hzero hT hU
  rw [Fintype.sum_prod_type]
  unfold tensorPair L' at ht
  simpa only [mul_assoc] using ht

theorem near_kronecker_asymmetric_cardinality_free7 :
    ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^4) F T → NearMatrix (m^7) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by
  classical
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 bF bF' hG hT hT'
  have a := (nearMatrix_iff_hull (.refl _)).1 hT
  have b := (nearMatrix_iff_hull (.refl _)).1 hT'
  refine (nearMatrix_iff_hull (Equiv.prodProdProdComm α β α' β')).2 ?_
  refine hull_tensor_asymmetric_cardinality_free7
    (F.image fun f (i : α × β) => f i.1 i.2)
    (F'.image fun f (i : α' × β') => f i.1 i.2)
    (G.image fun g (p : (α × β) × (α' × β')) => g (p.1.1,p.2.1) (p.1.2,p.2.2))
    (fun i => T i.1 i.2) (fun i => T' i.1 i.2) m hm h1 h2
    ?_ ?_ ?_ a b
  · exact Finset.forall_mem_image.2 fun f hf i => bF f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf i => bF' f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩

#print axioms rounds_of_hull7
#print axioms tensor_asymmetric_field7
#print axioms near_kronecker_asymmetric_cardinality_free7
end Nightfall.GLN
