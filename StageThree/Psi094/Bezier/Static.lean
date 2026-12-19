import Psi094.Bezier.Kernel
import Psi094.Continuous.Pair

/-! An integer-computable, increasing upper bound for exp(t/2) π₀/H.
We use 22 as the comparison point and the 64th power of the tangent
bound for the exponential over one sixty-fourth of the distance. -/
namespace Psi094.Bezier
open Buthe.StageTwo.Opt.OSBridge Psi094.Weight Psi094.Continuous
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def border (k : ℕ) := (84881+(k:ℝ))/2048
def base (t : ℝ) := 1+(22-t/2)/64
def price (k : ℕ) := (cost k:ℝ)/Bezier.scale

theorem exp22 : Real.exp 22 ≤ 3584913000 := by
  have h : Real.exp 1 ≤ 271828183/100000000 := by linarith [Real.exp_one_lt_d9]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le h 22
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  linarith

lemma burn_tangent {t : ℝ} (ht : t ≤ 44) :
    burn 37500000000 t ≤ 3584913000 * (piC / 37500000000) / (base t)^64 := by
  have hh : 0 < base t := by unfold base;linarith
  have he : base t ≤ Real.exp ((22-t/2)/64) := by
    simpa only [base,add_comm] using Real.add_one_le_exp ((22-t/2)/64)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le he 64) (Real.exp_pos (t/2)).le
  rw [← Real.exp_nat_mul,← Real.exp_add,show t/2 + ((64:ℕ):ℝ)*((22-t/2)/64)=22 by push_cast;ring] at hu
  rw [le_div_iff₀ (by positivity),burn,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hu.trans exp22) (by unfold piC;positivity)

def denom (k : ℕ) : ℕ := 262144+(90112-(84881+k))

lemma denom_pos (k : ℕ) : 0 < denom k := by unfold denom;omega

lemma ratio {k : ℕ} (hk : k < ncell) : base (border k) = (denom k:ℝ)/262144 := by
  have h : 84881+k ≤ 90112 := by unfold ncell at hk;omega
  unfold base border denom
  rw [Nat.cast_add,Nat.cast_sub h]
  push_cast
  ring

theorem price_bound {k : ℕ} (hk : k < ncell) : burn 37500000000 (border k) ≤ price k := by
  let p : ℕ := 3584913000*3141592654*Bezier.scale*262144^64
  let d : ℕ := 1000000000*37500000000*(denom k)^64
  have hp := denom_pos k
  have hd : 0 < d := by unfold d;positivity
  have hc : cost k = p/d+1 := rfl
  have h1 : (p:ℝ)/d ≤ cost k := by
    rw [hc,Nat.cast_add,Nat.cast_one]
    exact (nat_div_real_bounds p d hd).2.le
  have ht : border k ≤ 44 := by
    have hu : (k:ℝ) < 4736 := by exact_mod_cast hk
    unfold border
    linarith
  refine (burn_tangent ht).trans ?_
  rw [price,le_div_iff₀ (by norm_num [Bezier.scale]),ratio hk]
  refine le_trans (le_of_eq ?_) h1
  have he : (0:ℝ) < denom k := by exact_mod_cast hp
  unfold piC p d
  push_cast
  rw [div_pow]
  field_simp <;> ring

#print axioms price_bound
end
end Psi094.Bezier
