import Init

namespace Buthe.StageTwo.Geometric

/-- Numerator of 1 + p/q + ... + (p/q)^(n-1), with denominator q^(n-1)
    for n > 0. Use integer arithmetic for an exact tail majorant. -/
def numerator (p q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => q * numerator p q n + p^n

private theorem assocMul (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b c, Nat.mul_add, ih]

private theorem interchange (a b v : Nat) : a*(b*v) = b*(a*v) := by
  rw [←assocMul, Nat.mul_comm a b, assocMul]

private theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

/-- Cleared-denominator formula for every finite geometric sum. The
    nonnegative gap is the exact integer q - p. -/
theorem exact_sum (p gap n : Nat) :
    gap * numerator p (p+gap) n + p^n = (p+gap)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change gap * ((p+gap)*numerator p (p+gap) n + p^n) + p^(n+1) = (p+gap)^(n+1)
    rw [Nat.mul_add, interchange gap (p+gap), Nat.pow_succ, Nat.mul_comm (p^n) p,
      Nat.add_assoc]
    have combined : gap * p^n + p * p^n = (p+gap)*p^n := by
      rw [distribute, Nat.add_comm]
    rw [combined, ←Nat.mul_add, ih, Nat.pow_succ, Nat.mul_comm]

/-- Uniform upper bound after multiplication by a nonnegative numerator.
    No floating-point or finite-precision assumption enters this inequality. -/
theorem scaled_upper (p gap n c : Nat) :
    c * (gap * numerator p (p+gap) n) ≤ c * (p+gap)^n := by
  apply Nat.mul_le_mul_left
  rw [←exact_sum p gap n]
  exact Nat.le_add_right _ _

end Buthe.StageTwo.Geometric
