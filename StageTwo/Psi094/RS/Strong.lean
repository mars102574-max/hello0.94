import Psi094.RS.Solve
import Zeta.RiemannSiegel.FirstOrder

/-! Transfer the polynomial certificate to the existing linear-free
Hardy Z approximant. The main sum, phase and cutoff are unchanged. -/
namespace Psi094.RS
open Real Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def remainder0 (t : ℝ) :=
  hardyZErrorBoundRS t + 307/10000 * (t / (2*π)) ^ (-(3/4) : ℝ)

theorem sharpen {t : ℝ} (ht : 16 ≤ t / (2*π)) :
    |hardyZRemainderRS₀ t| ≤ remainder0 t := by
  have hT : 0 < t / (2*π) := by linarith
  let T := t / (2*π)
  let ν := ⌊Real.sqrt T⌋₊
  let p := Real.sqrt T - (ν : ℝ)
  have hl : 0 ≤ p := sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))
  have hu : p ≤ 1 := sub_le_iff_le_add.mpr
    (by rw [add_comm]; exact (Nat.lt_floor_add_one (Real.sqrt T)).le)
  have hd : |(-1 : ℝ)^ν * T^(-(1/4) : ℝ) * (correctionLinear p / Real.sqrt T)| ≤
      307/10000 * T^(-(3/4) : ℝ) := by
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hT _),abs_of_pos (Real.sqrt_pos.2 hT),
      Real.sqrt_eq_rpow]
    have hpos : 0 < T := hT
    calc T^(-(1/4) : ℝ) * (|correctionLinear p| / T^(1/2 : ℝ))
        ≤ T^(-(1/4) : ℝ) * (307/10000 / T^(1/2 : ℝ)) := by
          gcongr
          exact linear hl hu
      _ = 307/10000 * (T^(-(1/4) : ℝ) / T^(1/2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_sub hpos]; norm_num
  have hdiff : hardyZRemainderRS₀ t = hardyZRemainderRS t -
      (-1 : ℝ)^ν * T^(-(1/4) : ℝ) * (correctionLinear p / Real.sqrt T) := by
    unfold hardyZRemainderRS₀ hardyZRemainderRS hardyZApproximantRS₀ hardyZApproximantRS
    dsimp only [p,ν,T]
    ring
  rw [hdiff]
  exact (abs_sub _ _).trans (add_le_add (abs_hardyZRemainderRS_le ht) hd)

theorem improvement {t : ℝ} (ht : 16 ≤ t / (2*π)) :
    remainder0 t < hardyZErrorBoundRS₀ t := by
  have hp : 0 < t / (2*π) := by linarith
  unfold remainder0 hardyZErrorBoundRS₀
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
    (Real.rpow_pos_of_pos hp _)) _

#print axioms sharpen
#print axioms improvement
end
end Psi094.RS

