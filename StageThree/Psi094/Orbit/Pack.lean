import Psi094.Orbit.Kernel
import Opt.OSFFTBridgeCore

/-! Linear identities in radix 2^128, independent of any bound on
intermediate digits. A bound is needed only when extracting bits. -/
namespace Psi094.Orbit
open Finset Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 150000

def pack (m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range m, 2^(128*i)*f i

@[simp] theorem pack_zero (f : ℕ → ℕ) : pack 0 f = 0 := by simp [pack]

theorem pack_eq {m : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < m → f i = g i) :
    pack m f = pack m g :=
  Finset.sum_congr rfl (fun i hi => congrArg (fun v => 2^(128*i)*v) (h i (mem_range.mp hi)))

theorem pack_cons (m : ℕ) (f : ℕ → ℕ) :
    pack (m+1) f = 2^128*pack m (fun i => f (i+1)) + f 0 := by
  rw [pack,Finset.sum_range_succ',pack]
  simp only [mul_zero,pow_zero,one_mul,Finset.mul_sum]
  refine congrArg (fun z => z + f 0) ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.mul_succ,add_comm (128*i),pow_add,mul_assoc]

theorem pack_concat (m n : ℕ) (f : ℕ → ℕ) :
    stack m (pack m f) (pack n (fun i => f (m+i))) = pack (m+n) f := by
  simp only [stack,nat_add_eq,nat_shiftLeft_mul,nat_mul_eq,slot]
  rw [pack,pack,pack,Finset.sum_range_add,Finset.sum_mul]
  refine congrArg (fun z => (∑ i ∈ range m, 2^(128*i)*f i) + z) ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_add,pow_add]
  ring

theorem pack_add (m : ℕ) (f g : ℕ → ℕ) :
    pack m f + pack m g = pack m (fun i => f i + g i) := by
  simp only [pack,mul_add,Finset.sum_add_distrib]

theorem pack_scale (c m : ℕ) (f : ℕ → ℕ) :
    c * pack m f = pack m (fun i => c * f i) := by
  rw [pack,pack,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem pack_sub {m : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < m → g i ≤ f i) :
    pack m f - pack m g = pack m (fun i => f i - g i) := by
  have he : pack m (fun i => f i-g i) + pack m g = pack m f := by
    rw [pack_add]
    exact pack_eq fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem ones_pack (m : ℕ) : ones m = pack m (fun _ => 1) := by
  have h : 2^(128*m) = (2^128-1) * pack m (fun _ => 1) + 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pack_cons,Nat.mul_succ,pow_add,ih]
      norm_num
      ring
  change ((1:ℕ) <<< (128*m) - 1) / (2^128-1) = _
  rw [Nat.shiftLeft_eq,one_mul,h,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by norm_num)

#print axioms ones_pack
end Psi094.Orbit
