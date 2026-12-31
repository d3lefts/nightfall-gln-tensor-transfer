import ForMathlib.ValuedLattice.Basic
import Nightfall.SpectralStaircase


open scoped BigOperators
namespace Nightfall.IntegralSpectral
variable {B L : Type*} [BooleanAlgebra B] [CompleteMetricLattice L]

/-- Uses the native GLN complete metric lattice, including its actual
    strictly monotone dimension and rank-zero normalization. The remaining
    arguments are indicator restriction, preimage and part valuation laws. -/
theorem native_metric_staircase (part : BoundedLatticeHom B L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (ha : ∀ x, Antitone (fun i => r i x))
    (rzero : ∀ x, r 0 x = x)
    (rcomp : ∀ j k x, r k (r j x) = r (j+k) x)
    (mass : B → ℝ) (n : ℕ) (rn : ∀ x, r n x = ⊥)
    (ranknull : ∀ j x, val x = val (x ⊓ pre j ⊥) + val (r j x))
    (vmass : ∀ k ≤ n, ∀ U, val (part U ⊓ pre k ⊥) = (k : ℝ)*mass U)
    (U : ℕ → B) :
    val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (prefixMeet U i) :=
  spectral_valuation_complete part r pre gc (OrderHomClass.mono part)
    (map_inf part) ha rzero rcomp val mass n rn
    (fun h h' => MetricLattice.eq_of_le_of_val_le h h') ranknull vmass
    CompleteMetricLattice.val_bot U

theorem native_metric_torsion (part : BoundedLatticeHom B L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (ha : ∀ x, Antitone (fun i => r i x))
    (rzero : ∀ x, r 0 x = x)
    (rcomp : ∀ j k x, r k (r j x) = r (j+k) x)
    (mass : B → ℝ) (n : ℕ)
    (ranknull : ∀ j x, val x = val (x ⊓ pre j ⊥) + val (r j x))
    (vmass : ∀ k ≤ n, ∀ U, val (part U ⊓ pre k ⊥) = (k : ℝ)*mass U)
    (j k : ℕ) (hjk : j+k ≤ n) (U : B) :
    r j (part U ⊓ pre (j+k) ⊥) = part U ⊓ pre k ⊥ :=
  spectral_torsion_transport part r pre gc ha rzero rcomp val mass n
    (fun h h' => MetricLattice.eq_of_le_of_val_le h h') ranknull vmass j k hjk U

/-- Actual original monotone-window dimension corollary, on the native
    valuation interface. -/
theorem native_metric_nested (part : BoundedLatticeHom B L) (r pre : ℕ → L → L)
    (gc : ∀ i, GaloisConnection (r i) (pre i))
    (ha : ∀ x, Antitone (fun i => r i x))
    (rzero : ∀ x, r 0 x = x)
    (rcomp : ∀ j k x, r k (r j x) = r (j+k) x)
    (mass : B → ℝ) (n : ℕ) (rn : ∀ x, r n x = ⊥)
    (ranknull : ∀ j x, val x = val (x ⊓ pre j ⊥) + val (r j x))
    (vmass : ∀ k ≤ n, ∀ U, val (part U ⊓ pre k ⊥) = (k : ℝ)*mass U)
    (U : ℕ → B) (anti : Antitone U) :
    val (staircase part pre U) = ∑ i ∈ Finset.range n, mass (U i) := by
  rw [native_metric_staircase part r pre gc ha rzero rcomp mass n rn ranknull vmass U]
  simp [prefix_fixed U anti]

end Nightfall.IntegralSpectral
