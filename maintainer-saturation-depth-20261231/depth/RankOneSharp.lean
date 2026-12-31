module
public import RankOneDepth
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Price.Cuts.RankOneSharp

def F : Fin 1 → Fin 2 → ℤ := fun _ => ![1,-2]
def c : Fin 1 → ℝ := fun _ => 0
def S := premises 1 F c 0
def M : Fin 2 → ℤ := unitV 1
def V : Fin 2 → ℝ := ![2,1]
def w : Fin 2 → ℝ := ![1,1/2]

theorem w_real : w ∈ realFeasible S := by
  apply premises_real_iff.mpr
  refine ⟨?_,?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro k hk; fin_cases k; norm_num [F,evalK,w,Fin.sum_univ_two]

theorem dim_one : Module.finrank ℝ (Submodule.span ℝ (realFeasible S)) = 1 := by
  have hspan : Submodule.span ℝ (realFeasible S) ≤ Submodule.span ℝ ({V} : Set (Fin 2 → ℝ)) := by
    apply Submodule.span_le.mpr
    intro y hy
    have hy' := (premises_real_iff.mp hy).2 0 (by norm_num [c])
    simp [F,evalK,Fin.sum_univ_two] at hy'
    apply Submodule.mem_span_singleton.mpr
    refine ⟨y 1,?_⟩
    funext i
    fin_cases i <;> simp [V,Pi.smul_apply] <;> linarith
  have hv : V ≠ 0 := by intro h; have hh := congrFun h 0; norm_num [V] at hh
  have hle := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hv] at hle
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (realFeasible S)) := by
    apply Nat.pos_of_ne_zero
    intro h
    have hw : w ∈ Submodule.span ℝ (realFeasible S) := Submodule.subset_span w_real
    rw [Submodule.finrank_eq_zero.mp h,Submodule.mem_bot] at hw
    have hh := congrFun hw 0
    norm_num [w] at hh
  omega

theorem M_near : Near (1 : ℚ) (Pool F c 0) M := by
  intro l hl hkill
  have h := kills_iff.mp hkill 0 (by norm_num [c])
  have h₀ := hl 0
  simp [pairZ,F,Fin.sum_univ_two] at h
  have hbound : |l 0| ≤ 1 := by exact_mod_cast h₀
  have h1 : l 1 = 0 := by have h' := abs_le.mp hbound; omega
  simp [M,unitV,pairZ,h1]

/-- The rank-one one-round upper bound is sharp, even in two coordinates. -/
theorem exact_one : IsLeast {n : ℕ | DerAt S n M 0} 1 := by
  constructor
  · exact (near_rank_one_depth_iff (B := 1) (by norm_num) dim_one.le).mp M_near
  · intro n hn
    by_contra! hh
    have hz : n = 0 := by omega
    have h := hn.no_cut_real hz w_real
    norm_num [M,eval_unit_form,w] at h

#print axioms dim_one
#print axioms M_near
#print axioms exact_one
end Nightfall.GLN.Price.Cuts.RankOneSharp
end
