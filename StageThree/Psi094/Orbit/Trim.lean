import Psi094.Orbit.Pack

/-! Proof that the one word operation divides each digit by 2^48.
The mask is applied after shifting. In particular, no bits from a
neighbouring digit can survive the division. -/
namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSKernel Buthe.StageTwo.Opt.OSBridge
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem head_bound {x : ℕ} (hx : x < 2^112) : x / 2^48 < 2^64 := by
  exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^48)).mpr (by norm_num at *; omega)

theorem cut_pack {m : ℕ} {f : ℕ → ℕ} (hf : ∀ i, i < m → f i < 2^112) :
    ((pack m f >>> 48) &&& pack m (fun _ => 2^64-1)) = pack m (fun i => f i / 2^48) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hu := hf 0 (by omega)
    have hl := head_bound hu
    have ih' := ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega))
    rw [pack_cons,pack_cons,pack_cons]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_mul_add _ (by norm_num at hu ⊢;omega : f 0 < 2^128),
      Nat.testBit_two_pow_mul_add _ (by norm_num : 2^64-1 < 2^128),
      Nat.testBit_two_pow_mul_add _ (by norm_num at hl ⊢;omega : f 0 / 2^48 < 2^128)]
    by_cases hj : j < 128
    · rw [ite_eq_left hj,ite_eq_left hj,Nat.testBit_two_pow_sub_one]
      by_cases he : j < 64
      · rw [ite_eq_left (by omega : 48+j < 128),Nat.testBit_div_two_pow,add_comm 48 j]
        simp [he]
      · have hw : f 0 / 2^48 < 2^j :=
          hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hw]
        simp [he]
    · rw [ite_eq_right hj,ite_eq_right hj,ite_eq_right (by omega : ¬48+j < 128),
        show 48+j-128=48+(j-128) by omega]
      have hq := congrArg (fun n => Nat.testBit n (j-128)) ih'
      simpa only [Nat.testBit_and,Nat.testBit_shiftRight] using hq

theorem trim_pack {m : ℕ} {f : ℕ → ℕ} (hf : ∀ i, i < m → f i < 2^112) :
    trim m (pack m f) = pack m (fun i => f i / Q48) := by
  change ((pack m f >>> 48) &&& (low64 * ones m)) = _
  rw [ones_pack,pack_scale]
  simp only [mul_one]
  exact cut_pack hf

#print axioms trim_pack
end Psi094.Orbit
