import Psi094.RS.Regular
import Psi094.RS.Residual

/-! Recover the value and the third derivative from the four
regularized product equations. This avoids dividing by cos(2πp). -/
namespace Psi094.RS
open Real Poly Zeta.RiemannSiegel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

theorem positive_d {z : ℝ} (h : |z| ≤ 1) : 3/5 ≤ d rad 0 z := by
  rw [d,pow_zero,one_mul]
  apply S_low
  rw [b,rad,abs_mul,abs_of_pos (by positivity : (0:ℝ) < π/2)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_one _).le

theorem d_abs (z : ℝ) (n : ℕ) : |d rad n z| ≤ 2^n := by
  rw [d,abs_mul,abs_pow,rad]
  simpa using mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) radial.fst n)
    (S_abs n (b (π/2) z)) (abs_nonneg _) (by positivity)

private theorem charge {z x k : ℝ} (n : ℕ) (h : |x| ≤ k) :
    |d rad n z*x| ≤ 2^n*k := by
  rw [abs_mul]
  exact mul_le_mul (d_abs z n) h (abs_nonneg _) (by positivity)

private theorem solve {x y e : ℝ} (hy : 3/5 ≤ y) (h : |y*x| ≤ 3/5*e) :
    |x| ≤ e := by
  rw [abs_mul,abs_of_pos (by linarith : 0 < y)] at h
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans h)
    (by norm_num : (0:ℝ)<3/5)

theorem invert {F : ℕ → ℝ → ℝ} {z : ℝ} (h : |z| ≤ 1) (hf : Derivs F)
    (he : ∀ x, d rad 0 x * F 0 x = a0 rad x) :
    |F 0 z - val z p0| ≤ 2/10^16 ∧ |F 3 z - val z p3| ≤ 4/10^12 := by
  have h0 := positive_d h
  obtain ⟨j1,j2,j3⟩ := products rad z hf he
  have e0 : |F 0 z - val z p0| ≤ 2/10^16 := by
    apply solve h0
    rw [mul_sub,he]
    exact (Test.residual0 h).trans (by norm_num)
  have e1 : |F 1 z - val z p1| ≤ 3/10^15 := by
    have r := abs_le.mp (Test.residual1 h)
    have h10 := abs_le.mp (charge (z:=z) 1 e0)
    apply solve h0
    rw [abs_le]
    unfold rad at *
    constructor <;> linarith only [j1,r.1,r.2,h10.1,h10.2]
  have e2 : |F 2 z - val z p2| ≤ 2/10^13 := by
    have r := abs_le.mp (Test.residual2 h)
    have h20 := abs_le.mp (charge (z:=z) 2 e0)
    have h21 := abs_le.mp (charge (z:=z) 1 e1)
    apply solve h0
    rw [abs_le]
    unfold rad at *
    constructor <;> linarith only [j2,r.1,r.2,h20.1,h20.2,h21.1,h21.2]
  refine ⟨e0,solve h0 ?_⟩
  have r := abs_le.mp (Test.residual3 h)
  have h30 := abs_le.mp (charge (z:=z) 3 e0)
  have h31 := abs_le.mp (charge (z:=z) 2 e1)
  have h32 := abs_le.mp (charge (z:=z) 1 e2)
  rw [abs_le]
  unfold rad at *
  constructor <;> linarith only [j3,r.1,r.2,h30.1,h30.2,h31.1,h31.2,h32.1,h32.2]

theorem approx {c h z : ℝ} (hb : Branch c h) (hz : |z| ≤ 1) :
    |correction (c+h*z) - val z p0| ≤ 2/10^16 ∧
    |h^3*iteratedDeriv 3 correction (c+h*z) - val z p3| ≤ 4/10^12 := by
  simpa only [atP,pow_zero,one_mul,iteratedDeriv_zero] using
    invert hz (step c h) (regular hb)

theorem third {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |iteratedDeriv 3 correction p| ≤ 64*(454/1000+4/10^12) := by
  obtain ⟨c,h,z,hb,hz,rfl⟩ := locate h0 h1
  have hm := (approx hb hz).2
  have hu := four_bound z p3 peak hz
  have hh : |h| = 1/4 := by
    rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have he := (abs_sub_abs_le_abs_sub _ _).trans hm
  rw [abs_mul,abs_pow,hh] at he
  push_cast at hu
  linarith only [hu,he]

theorem linear {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |correctionLinear p| ≤ 307/10000 := by
  rw [correctionLinear_eq,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<96*π^2)]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (third h0 h1).trans ?_
  have h : (3141/1000:ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  nlinarith only [pow_le_pow_left₀ (by norm_num) h 2]

#print axioms approx
#print axioms third
#print axioms linear
end
end Psi094.RS

