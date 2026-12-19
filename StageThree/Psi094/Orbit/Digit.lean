import Psi094.Orbit.Model

namespace Psi094.Orbit
open Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
set_option autoImplicit false
set_option maxHeartbeats 450000

def digit (w i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w (Nat.mul slot i)) (Nat.sub lane 1)

theorem digit_eq (w i : ℕ) : digit w i = (w / 2^(128*i)) % 2^128 := by
  change ((w >>> (128*i)) &&& (2^128-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

theorem read_pack {m i : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j, j < m → f j < 2^128) (hi : i < m) : digit (pack m f) i = f i := by
  rw [digit_eq]
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    rw [pack_cons]
    have he := hf 0 (by omega)
    cases i with
    | zero =>
      rw [mul_zero,pow_zero,Nat.div_one,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt he]
    | succ i =>
      rw [Nat.mul_succ,add_comm (128*i),pow_add,← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by norm_num : (0:ℕ)<2^128),Nat.div_eq_of_lt he,add_zero]
      exact ih (i:=i) (f:=fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)

theorem Near.digit_le {e x : ℝ} {z : ℕ} (h : Near e z x)
    (he : e ≤ 100000000) (hx : |x| ≤ 1/12) : z ≤ 2*Q48 := by
  have hh := (abs_le.mp (h.small he hx)).2
  have hu : (z:ℝ) ≤ 2*Q48R := by
    norm_num [val,Q48R,Q48] at hh ⊢
    exact_mod_cast (show (z:ℝ) ≤ 562949953421312 by linarith)
  exact_mod_cast hu

#print axioms read_pack
end Psi094.Orbit
