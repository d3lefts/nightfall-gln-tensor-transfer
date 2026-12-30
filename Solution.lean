module

public import GLNQuantitative

@[expose] public section

namespace Nightfall.GLN.Price.Cuts.Rank
open Nightfall.GLN.Price.IterationLimit

/-- At height seven each target outside the pool needs exactly two rounds.
The full residual product is at least 21/20 for every finite set of primes. -/
theorem pool_separation {f : Fin 6 → ℤ} (hout : liftZ f ∉ Pool offers price 0) :
    Exact 7 offers price f 0 ∧
    IsLeast {n : ℕ | DerAt (premises 7 offers price 0) n f 0} 2 ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∀ v ∈ Products 7 S (Pool offers price 0) f, 21/20 ≤ v := by
  rw [four_pool] at hout
  exact four_separation hout

/-- A primitive family separates recovery from the best product by arbitrarily much. -/
theorem pool_unbounded (T : ℚ) :
    ∃ n : ℕ, 1 ≤ n ∧ Primitive (M n) ∧ Near 7 (Pool offers price 0) (M n) ∧
      T < 7 * (3 * (n : ℚ) + 1) / 20 ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        IsLeast (Products 7 S (Pool offers price 0) (M n)) (7 * (3 * (n : ℚ) + 1) / 20) := by
  rw [four_pool]
  exact fixed_unbounded T

open Blocks

/-- Repeating the third unit target in k blocks gives the exact optimum 21k/20. -/
theorem pool_repeat {S : Finset ℕ} (k : ℕ) (hk : 0 < k) (hS : ∀ p ∈ S, Nat.Prime p) :
    liftZ (repeated (Fin k) gapTarget) ∉ blocks (Fin k) (Pool offers price 0) ∧
    Near 7 (blocks (Fin k) (Pool offers price 0)) (repeated (Fin k) gapTarget) ∧
    IsLeast (Products 7 S (blocks (Fin k) (Pool offers price 0)) (repeated (Fin k) gapTarget))
      (21 * (k : ℚ) / 20) := by
  rw [four_pool]
  exact repeated_gap k hk hS

end Nightfall.GLN.Price.Cuts.Rank
#print axioms Nightfall.GLN.Price.recover_of_product
#print axioms Nightfall.GLN.Price.optimal_iff
#print axioms Nightfall.GLN.Price.product_iff_shift
#print axioms Nightfall.GLN.Price.Cuts.realFeasible_stage
#print axioms Nightfall.GLN.Price.Cuts.stage_one_finite
#print axioms Nightfall.GLN.Price.Cuts.Merge.merge_all
#print axioms Nightfall.GLN.Price.Cuts.Merge.compress_closures
#print axioms Nightfall.GLN.Price.Cuts.Overhead.semantic_gap
#print axioms Nightfall.GLN.Price.Cuts.near_matrix_certificate
#print axioms Nightfall.GLN.Price.Cuts.least_matrix_certificate
#print axioms Nightfall.GLN.Price.Cuts.panel_lower_bound
#print axioms Nightfall.GLN.Price.Cuts.simultaneous_tests_sharp
#print axioms Nightfall.GLN.Price.Cuts.universal_matrix_price
#print axioms Nightfall.GLN.Price.Cuts.sparse_offers
#print axioms Nightfall.GLN.Price.Cuts.quotient_squeeze_rank
#print axioms Nightfall.GLN.Price.Cuts.box_squeeze
#print axioms Nightfall.GLN.Price.Cuts.rounds_closed
#print axioms Nightfall.GLN.Price.Cuts.rank_square
#print axioms Nightfall.GLN.Price.Cuts.near_depth_adaptive_iff
#print axioms Nightfall.GLN.Price.Cuts.near_matrix_depth_iff
#print axioms Nightfall.GLN.Price.Cuts.universal_matrix_depth
#print axioms Nightfall.GLN.Price.Cuts.Persistence.radius_survives
#print axioms Nightfall.GLN.Price.Cuts.Persistence.schedule_258
#print axioms Nightfall.GLN.Price.Cuts.Persistence.lower_258
#print axioms Nightfall.GLN.Price.Cuts.Rank.pool_separation
#print axioms Nightfall.GLN.Price.Cuts.Rank.pool_unbounded
#print axioms Nightfall.GLN.Price.Cuts.Rank.pool_repeat
