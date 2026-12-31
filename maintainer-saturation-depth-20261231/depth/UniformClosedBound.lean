module
public import UniformHeightDepth
@[expose] public section
noncomputable section
namespace Nightfall.GLN.Price.Cuts

/-- Closed elementary upper bound on the unconditional common syntactic
depth. For fixed height this is singly exponential in d log d. -/
theorem uniformDepth_closed_bound (d : ℕ) (B : ℤ) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    uniformDepth d B ≤ 2*d.factorial*B.toNat^d*(B.toNat+2)^d+1 := by
  have hb0 : 0 ≤ B := by omega
  have he : B * (d:ℤ) * cofactorBound d B = (d.factorial:ℤ) * B^d := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    unfold cofactorBound
    rw [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
  have hnat : (B * (d:ℤ) * cofactorBound d B).toNat = d.factorial*B.toNat^d := by
    rw [he,Int.toNat_mul (by positivity) (by positivity)]
    have hp (n : ℕ) : (B^n).toNat = B.toNat^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,Int.toNat_mul (by positivity) hb0,ih,pow_succ]
    simp [hp]
  have hf := flatDepth_le (W := fun _ => 2*B.toNat) (d := d) (w := 2*B.toNat)
    (fun _ _ _ => le_rfl)
  have hf' : flatDepth (fun _ => 2*B.toNat) d+1 ≤ 2*(B.toNat+2)^d := by
    have he : (2*B.toNat+2)/2+1 = B.toNat+2 := by omega
    simpa [he] using hf
  rw [uniformDepth,uniformCore,hnat]
  calc
    _ ≤ (d.factorial*B.toNat^d)*(2*(B.toNat+2)^d)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hf') 1
    _ = _ := by ring

#print axioms uniformDepth_closed_bound
end Nightfall.GLN.Price.Cuts
end
