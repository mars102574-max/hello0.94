import Psi094.Orbit.Trim

/-! Exact one-step filter on radix blocks. Since the entire numerator
is linear in the two input arrays, neither summand has to fit a slot.
The only range checks are on their difference at each index. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 600000

def numerator (c u v : ℕ) := rise c 1 u - fall c 1 u v
def advance (c u v : ℕ) := numerator c u v / Q48

def Safe (c u v : ℕ) := fall c 1 u v ≤ rise c 1 u ∧ numerator c u v < 2^112

theorem rise_pack (c m : ℕ) (f : ℕ → ℕ) :
    rise c (ones m) (pack m f) = pack m (fun i => rise c 1 (f i)) := by
  simp only [rise,ones_pack,nat_mul_eq,nat_add_eq,pack_scale,pack_add]

theorem fall_pack (c m : ℕ) (f g : ℕ → ℕ) :
    fall c (ones m) (pack m f) (pack m g) =
      pack m (fun i => fall c 1 (f i) (g i)) := by
  simp only [fall,ones_pack,nat_mul_eq,nat_add_eq,pack_scale,pack_add]

theorem turn_pack {c m : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i, i < m → Safe c (f i) (g i)) :
    turn m c (pack m f) (pack m g) = pack m (fun i => advance c (f i) (g i)) := by
  rw [turn,nat_sub_eq,rise_pack,fall_pack,pack_sub (fun i hi => (h i hi).1)]
  exact trim_pack (fun i hi => (h i hi).2)

#print axioms turn_pack
end Psi094.Orbit
