import Psi094.RS.Error

/-! Pointwise comparison between the four left and right derivatives
and their rational representations. -/
namespace Psi094.RS
open Real Poly
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

namespace Test
variable {z : ℝ}

theorem av (z : ℝ) : val z ta = a z := by simp [ta,val,a];ring
theorem bv (z : ℝ) : val z tb = b r z := by
  simp only [tb,val,Rat.cast_zero,zero_add,mul_zero,add_zero,b]
  ring
theorem wv (z : ℝ) : val z tw = w r z := by rw [tw,val_mul,av,bv,w]
theorem vv (z : ℝ) : val z tv = v r z := by
  simp only [tv,val,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,mul_zero,add_zero,v]
  ring
theorem gv : (tg:ℝ) = g r := by rw [tg,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,g]

theorem B (h : |z| ≤ 1) (j : ℕ) :
    Near 2 2 (S j (b (π/2) z)) (val z (ser j tb)) := by
  rw [value_ser,bv]
  exact (b_near h).series_at j

theorem W (h : |z| ≤ 1) (j : ℕ) :
    Near 2 2 (f (π/2) j z) (val z (F j)) := by
  rw [F,value_ser,wv]
  exact (w_near h).series_at j

theorem dn0 (h : |z| ≤ 1) : Near 2 2 (d (π/2) 0 z) (val z (D 0)) := by
  simp only [d,D,val_scale,pow_zero,Rat.cast_one,one_mul]
  exact B h 0

theorem dn1 (h : |z| ≤ 1) : Near 4 6 (d (π/2) 1 z) (val z (D 1)) := by
  rw [d,D,val_scale,pow_one,pow_one]
  exact (radial.mul (B h 1)).relax (by norm_num) (by norm_num)

theorem dn2 (h : |z| ≤ 1) : Near 8 16 (d (π/2) 2 z) (val z (D 2)) := by
  rw [d,D,val_scale,Rat.cast_pow]
  exact (radial.sq.mul (B h 2)).relax (by norm_num) (by norm_num)

theorem dn3 (h : |z| ≤ 1) : Near 16 40 (d (π/2) 3 z) (val z (D 3)) := by
  rw [d,D,val_scale,Rat.cast_pow]
  exact (radial.cube.mul (B h 3)).relax (by norm_num) (by norm_num)

theorem an0 (h : |z| ≤ 1) : Near 2 2 (a0 (π/2) z) (val z A0) := by
  rw [a0,A0,val_mul,av]
  exact ((Near.same (alow h)).mul (W h 0)).relax (by norm_num) (by norm_num)

theorem an1 (h : |z| ≤ 1) : Near 6 10 (a1 (π/2) z) (val z A1) := by
  simp only [a1,A1,val_plus,val_scale,val_mul,av,vv,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
    Rat.cast_ofNat]
  have l := (Near.same (by norm_num : |(-1/4:ℝ)| ≤ 1)).mul (W h 0)
  have m := (((Near.same (alow h)).mul (v_near h)).mul (W h 1))
  exact (l.add m).relax (by norm_num) (by norm_num)

theorem an2 (h : |z| ≤ 1) : Near 14 30 (a2 (π/2) z) (val z A2) := by
  simp only [a2,A2,val_plus,val_scale,val_mul,av,vv,gv,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
    Rat.cast_ofNat]
  rw [mul_comm (g r) (a z),← pow_two (v r z)]
  have t := Near.same (alow h)
  have l := (((Near.same (by norm_num : |(-1/2:ℝ)| ≤ 1)).mul (v_near h)).add
    (t.mul g_near)).mul (W h 1)
  have m := (t.mul (v_near h).sq).mul (W h 2)
  exact (l.add m).relax (by norm_num) (by norm_num)

theorem an3 (h : |z| ≤ 1) : Near 40 100 (a3 (π/2) z) (val z A3) := by
  simp only [a3,A3,val_plus,val_scale,val_mul,av,vv,Rat.cast_mul,gv,Rat.cast_div,
    Rat.cast_neg,Rat.cast_ofNat]
  rw [← pow_two (v r z),← pow_succ (v r z) 2,
    show 3*g r*(a z*v r z) = 3*a z*v r z*g r by ring]
  have t := Near.same (alow h)
  have u := Near.same (by norm_num : |(-3/4:ℝ)| ≤ 1)
  have l := (u.mul g_near).mul (W h 1)
  have e := (((Near.same (by norm_num : |(3:ℝ)| ≤ 3)).mul t).mul (v_near h)).mul g_near
  have m := ((u.mul (v_near h).sq).add e).mul (W h 2)
  have n := (t.mul (v_near h).cube).mul (W h 3)
  exact ((l.add m).add n).relax (by norm_num) (by norm_num)

#print axioms dn3
#print axioms an3
end Test
end
end Psi094.RS

