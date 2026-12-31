module
public import RankOneDepth
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Price.Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The geometric input used in the dimension-only bound is unconditional
when the affine dimension is one (even in arbitrary ambient dimension). -/
theorem empty_flat_affine_line (A : Set (ι → ℝ))
    (hne : A.Nonempty) (hc : IsCompact A) (hcv : Convex ℝ A)
    (he : ∀ z : ι → ℤ, integral ℝ z ∉ A)
    (hd : diffDim A = 1) : BetweenLevels A ∨ NarrowForm A := by
  classical
  obtain ⟨p,hp⟩ := hne
  have hq' : ∃ q ∈ A, q ≠ p := by
    by_contra! h
    have hz : diffSpan A = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro v ⟨x,hx,y,hy,rfl⟩
      rw [h x hx,h y hy,sub_self]
      exact Submodule.zero_mem _
    unfold diffDim at hd
    rw [hz,finrank_bot] at hd
    omega
  obtain ⟨q,hq,hqp⟩ := hq'
  have hi : ∃ i, q i ≠ p i := by
    by_contra! h
    exact hqp (funext h)
  obtain ⟨i,hi⟩ := hi
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn ⟨p,hp⟩ (continuous_apply i).continuousOn
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨p,hp⟩ (continuous_apply i).continuousOn
  let x := v-u
  have hup : u i < v i := by
    have a : u i ≤ p i := hmin hp
    have b : p i ≤ v i := hmax hp
    have c : u i ≤ q i := hmin hq
    have d : q i ≤ v i := hmax hq
    rcases lt_or_gt_of_ne hi <;> linarith
  have hxpos : 0 < x i := by change 0 < v i-u i; linarith
  have hxne : x ≠ 0 := by intro h; rw [h] at hxpos; simp at hxpos
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one (show Module.finrank ℝ (diffSpan A)=1 from hd)
    (show x ∈ diffSpan A from Submodule.subset_span ⟨v,hv,u,hu,rfl⟩) hxne
  have hline : ∀ w ∈ A, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ w = u + a • x := by
    intro w hw
    have hmem : w-u ∈ diffSpan A := Submodule.subset_span ⟨w,hw,u,hu,rfl⟩
    rw [hspan] at hmem
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hei : a*x i = w i-u i := congrFun ha i
    have hlo := hmin hw
    have hhi := hmax hw
    change u i ≤ w i at hlo
    change w i ≤ v i at hhi
    refine ⟨a,nonneg_of_mul_nonneg_left (by rw [hei]; linarith) hxpos,?_,?_⟩
    · by_contra! hh
      change 0 < v i-u i at hxpos
      change a*(v i-u i) = w i-u i at hei
      nlinarith [mul_pos (sub_pos.mpr hh) hxpos]
    · rw [ha,add_sub_cancel]
  by_cases hf : ∃ f : ι → ℤ, 0 < evalK f x ∧ evalK f x < 1
  · obtain ⟨f,hfp,hft⟩ := hf
    right
    refine ⟨f,⟨v,hv,u,hu,?_⟩,?_⟩
    · intro h
      have heq : evalK f x = evalK f v - evalK f u := by
        rw [show x=v+ -u by rfl,ev_add,ev_minus]; ring
      linarith
    · intro w hw w' hw'
      obtain ⟨a,ha,h'a,rfl⟩ := hline w hw
      obtain ⟨b,hb,h'b,rfl⟩ := hline w' hw'
      rw [ev_add,ev_smul,ev_add,ev_smul,hd,Nat.cast_one]
      nlinarith [mul_nonneg hb hfp.le,mul_le_of_le_one_left hfp.le h'a]
  · push Not at hf
    obtain ⟨t,z,f,ht,hz,heq,hfx⟩ := no_small_pairing_integral x hxne hf
    have htpos : 0 < t := by linarith
    let n : ℤ := ⌈evalK f u⌉
    let a : ℝ := ((n : ℝ)-evalK f u)/t
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) htpos.le
    have ha' : a ≤ 1 := (div_le_iff₀ htpos).mpr (by
      have h := Int.ceil_lt_add_one (evalK f u)
      change (n : ℝ)-evalK f u ≤ 1*t
      linarith)
    let w := u + a • x
    have hwm : w ∈ A := by
      have he' : w = (1-a) • u + a • v := by
        funext j
        simp [w,x]
        ring
      rw [he']
      exact hcv hu hv (by linarith) ha (by ring)
    have hwf : evalK f w = (n : ℝ) := by
      rw [show w=u+a•x from rfl,ev_add,ev_smul,hfx]
      dsimp [a]
      field_simp
      ring
    let g (j : ι) := unitV j-z j • f
    have hgzero (j : ι) : evalK (g j) x = 0 := by
      change evalK (unitV j-z j • f) x = 0
      rw [eval_sub_form,eval_scale_form,eval_unit_form,hfx]
      have hxj : x j=t*(z j:ℝ) := congrFun heq j
      linarith only [hxj,show (z j:ℝ)*t=t*(z j:ℝ) by ring]
    have hgc (j : ι) (y : ι → ℝ) (hy : y ∈ A) : evalK (g j) y = evalK (g j) w := by
      obtain ⟨b,hb,h'b,rfl⟩ := hline y hy
      rw [ev_add,ev_smul,show w=u+a•x from rfl,ev_add,ev_smul,hgzero]
      simp
    have hfrac : ∃ j, (⌊evalK (g j) w⌋ : ℝ) < evalK (g j) w := by
      by_contra! h
      let l : ι → ℤ := fun j => ⌊evalK (g j) w⌋ + z j*n
      have hl : integral ℝ l = w := by
        funext j
        simp only [integral,l,Int.cast_add,Int.cast_mul]
        have h' := le_antisymm (Int.floor_le (evalK (g j) w)) (h j)
        rw [h',show g j=unitV j-z j • f from rfl,eval_sub_form,eval_scale_form,eval_unit_form,hwf]
        ring
      exact he l (hl.symm ▸ hwm)
    obtain ⟨j,hj⟩ := hfrac
    left
    exact ⟨g j,⌊evalK (g j) w⌋,fun y hy => by rw [hgc j y hy]; exact ⟨hj,Int.lt_floor_add_one _⟩⟩

#print axioms empty_flat_affine_line
end Nightfall.GLN.Price.Cuts
end
