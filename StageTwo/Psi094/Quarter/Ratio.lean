import Opt.OSFFTBridgeBase

/-! Stable evaluation of the Riemann–Siegel correction at both removable
singularities. The ratio is used through its product equation, so the
verifier does not divide by a small number. -/
namespace Psi094.Quarter
open Real Zeta.RiemannSiegel
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem positive_ratio {a t v : ℝ} (ha : 499/1000 ≤ a) (hb : a ≤ 501/1000)
    (ht : 0 < t) (hu : t ≤ 41/10000)
    (h : sin t * v = sin (a*t)) :
    a - 36/10^8 ≤ v ∧ v ≤ a + 141/10^8 := by
  have ha0 : 0 ≤ a := by linarith
  have hat : 0 ≤ a*t := by positivity
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_gt_three])
  have hsq : t^2 ≤ (41/10000:ℝ)^2 := by gcongr
  have h1 : (a*t)^3 ≤ (501/1000:ℝ)^3 * ((41/10000:ℝ)^2 * t) := by
    rw [mul_pow,pow_succ t 2]
    gcongr
  have h2 : t^3 ≤ (41/10000:ℝ)^2 * t := by rw [pow_succ];gcongr
  constructor
  · apply le_of_mul_le_mul_left _ hs
    rw [h]
    have hm := mul_le_mul_of_nonneg_right (Real.sin_le ht.le)
      (show (0:ℝ) ≤ a - 36/10^8 by linarith)
    linarith only [hm,Real.sin_ge_sub_cube hat,h1,ht]
  · apply le_of_mul_le_mul_left _ hs
    rw [h]
    have hm := mul_le_mul_of_nonneg_right (Real.sin_ge_sub_cube ht.le)
      (show (0:ℝ) ≤ a + 141/10^8 by linarith)
    have ht3 := mul_le_mul_of_nonneg_left hb (show 0 ≤ t^3 by positivity)
    linarith only [hm,Real.sin_le hat,ht3,h2,ht]

theorem ratio {x v : ℝ} (hx : |x| ≤ 1/1540)
    (h0 : x = 0 → v = 1/2)
    (h : sin (2*π*x) * v = sin ((1/2-x)*(2*π*x))) :
    |(1/2 - x + 1 / 2^21) - v| ≤ 94/10^8 := by
  let a := 1/2 - x
  let t := 2*π*x
  have ha : 499/1000 ≤ a := by dsimp [a];linarith [(abs_le.mp hx).2]
  have hb : a ≤ 501/1000 := by dsimp [a];linarith [(abs_le.mp hx).1]
  have ht : |t| ≤ 41/10000 := by
    dsimp [t]
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2*π by positivity)]
    have hπ : 2 * π ≤ (63:ℝ)/10 := by linarith [Real.pi_lt_d2]
    exact (mul_le_mul hπ hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hv : a - 36/10^8 ≤ v ∧ v ≤ a + 141/10^8 := by
    rcases lt_trichotomy t 0 with hneg | hz | hpos
    · apply positive_ratio ha hb (neg_pos.mpr hneg) (neg_le.mp (abs_le.mp ht).1)
      rw [Real.sin_neg,mul_neg,Real.sin_neg,neg_mul]
      exact congrArg Neg.neg h
    · have hx0 : x = 0 := by
        exact (mul_eq_zero.mp hz).resolve_left (by positivity)
      rw [h0 hx0]
      dsimp only [a]
      rw [hx0]
      norm_num
    · exact positive_ratio ha hb hpos (abs_le.mp ht).2 h
  dsimp only [a] at hv
  exact abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩

#print axioms ratio
end Psi094.Quarter
