import RobustRankTwo
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators
open Finset
namespace Nightfall.GLN.Robust
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [Field K] [CharZero K]

/-- A dimension certificate of two suffices: the generators can be actual integer
rows of the test, padded by zero if necessary. -/
theorem rank_two_factor (L : ι → κ → ℤ) (m : ℝ) (hm : 0 ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hRank : Module.finrank K (Submodule.span K (Set.range fun i : ι => fun j : κ => (L i j : K))) ≤ 2) :
    ∃ (r s : κ → ℤ) (a b : ι → K), Bounded m r ∧ Bounded m s ∧
      ∀ i j, (L i j : K) = a i * (r j : K) + b i * (s j : K) := by
  classical
  let row : ι → (κ → K) := fun i j => (L i j : K)
  obtain ⟨B,hB,hcard,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (Set.range row)
  have hcard2 : B.card ≤ 2 := hcard.trans_le hRank
  have hgen : ∃ (r s : κ → ℤ), Bounded m r ∧ Bounded m s ∧
      (B : Set (κ → K)) ⊆ ({(fun j => (r j : K)),(fun j => (s j : K))} : Set (κ → K)) := by
    by_cases hzero : B = ∅
    · refine ⟨0,0,fun j => by simpa using hm,fun j => by simpa using hm,?_⟩
      simp [hzero]
    · have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hzero)
      by_cases htwo : B.card = 2
      · obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp htwo
        obtain ⟨i,hi⟩ := hB (show x ∈ B by simp [hxy])
        obtain ⟨k,hk⟩ := hB (show y ∈ B by simp [hxy])
        refine ⟨L i,L k,hL i,hL k,?_⟩
        intro z hz
        have hz' : z = x ∨ z = y := by simpa [hxy] using hz
        simpa [row,hi,hk] using hz'
      · have hone : B.card = 1 := by omega
        obtain ⟨x,hx⟩ := card_eq_one.mp hone
        obtain ⟨i,hi⟩ := hB (show x ∈ B by simp [hx])
        refine ⟨L i,0,hL i,fun j => by simpa using hm,?_⟩
        intro z hz
        have hz' : z = x := by simpa [hx] using hz
        exact Or.inl (by simpa [row,hi] using hz')
  obtain ⟨r,s,hr,hs,hsub⟩ := hgen
  have hmem (i : ι) : row i ∈ Submodule.span K ({(fun j => (r j : K)),(fun j => (s j : K))} : Set (κ → K)) := by
    apply Submodule.span_mono hsub
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hcoeff (i : ι) := Submodule.mem_span_pair.mp (hmem i)
  choose a b hab using hcoeff
  refine ⟨r,s,a,b,hr,hs,?_⟩
  intro i j
  exact (congrFun (hab i) j).symm

theorem robust_tensor_of_rowrank_le_two
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (T : ι → K) (U : κ → K)
    (L : ι → κ → ℤ) (m : ℝ) (qF qG : ℕ)
    (hm : 2 ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, Bounded m g)
    (hRank : Module.finrank K (Submodule.span K (Set.range fun i : ι => fun j : κ => (L i j : K))) ≤ 2)
    (hT : RobustHull (m^3) qF F T) (hU : RobustHull (2*m^4) qG G U)
    (hneq : tensorPair L T U ≠ 0) : qF * qG ≤ tensorDetectCount F G L := by
  obtain ⟨r,s,a,b,hr,hs,hfact⟩ := rank_two_factor L m (by linarith) hL hRank
  exact rank_two_robust_tensor F G T U L m qF qG r s a b hm hJ hL hr hs hG hfact hT hU hneq

#print axioms rank_two_factor
#print axioms robust_tensor_of_rowrank_le_two
end Nightfall.GLN.Robust
