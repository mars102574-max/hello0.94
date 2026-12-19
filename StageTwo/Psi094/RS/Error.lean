import Psi094.RS.Jet
import Psi094.RS.SeriesPoly

/-! Propagate rounding and truncation in units of 10⁻¹⁸. Both inputs
are bounded, so products require just two cross terms. -/
namespace Psi094.RS
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

structure Near (r e x y : ℝ) : Prop where
  fst : |x| ≤ r
  snd : |y| ≤ r
  gap : |x-y| ≤ e/10^18

namespace Near
variable {x y a b r s e d : ℝ}

theorem same (h : |x| ≤ r) : Near r 0 x x := ⟨h,h,by simp⟩

theorem add (h : Near r e x y) (k : Near s d a b) :
    Near (r+s) (e+d) (x+a) (y+b) := by
  refine ⟨(abs_add_le ..).trans (add_le_add h.fst k.fst),
    (abs_add_le ..).trans (add_le_add h.snd k.snd),?_⟩
  rw [show x+a-(y+b) = x-y+(a-b) by ring,add_div]
  exact (abs_add_le ..).trans (add_le_add h.gap k.gap)

theorem sub (h : Near r e x y) (k : Near s d a b) :
    Near (r+s) (e+d) (x-a) (y-b) := by
  refine ⟨(abs_sub ..).trans (add_le_add h.fst k.fst),
    (abs_sub ..).trans (add_le_add h.snd k.snd),?_⟩
  rw [show x-a-(y-b) = x-y-(a-b) by ring,add_div]
  exact (abs_sub ..).trans (add_le_add h.gap k.gap)

theorem mul (h : Near r e x y) (k : Near s d a b) :
    Near (r*s) (r*d+e*s) (x*a) (y*b) := by
  have hr := (abs_nonneg _).trans h.fst
  have he := (abs_nonneg _).trans h.gap
  refine ⟨by rw [abs_mul];exact mul_le_mul h.fst k.fst (abs_nonneg _) hr,
    by rw [abs_mul];exact mul_le_mul h.snd k.snd (abs_nonneg _) hr,?_⟩
  rw [show x*a-y*b = x*(a-b)+(x-y)*b by ring,
      show (r*d+e*s)/10^18 = r*(d/10^18)+e/10^18*s by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.fst k.gap (abs_nonneg _) hr)
    (mul_le_mul h.gap k.snd (abs_nonneg _) he)

theorem relax (h : Near r e x y) {r' e' : ℝ} (hr : r ≤ r') (he : e ≤ e') :
    Near r' e' x y :=
  ⟨h.fst.trans hr,h.snd.trans hr,h.gap.trans (by gcongr)⟩

theorem sq (h : Near r e x y) : Near (r*r) (r*e+e*r) (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h

theorem cube (h : Near r e x y) :
    Near (r*r*r) (r*r*e+(r*e+e*r)*r) (x^3) (y^3) := by
  simpa only [show (3:ℕ)=2+1 from rfl,pow_succ] using h.sq.mul h

theorem series_at (h : Near 2 1 x y) (j : ℕ) :
    Near 2 2 (S j x) (series j 26 y) := by
  have hs := series_close j h.snd
  have ha := S_abs j y
  refine ⟨(S_abs j x).trans (by norm_num),?_,?_⟩
  · rw [abs_le] at hs ha ⊢
    constructor <;> linarith
  · refine (abs_sub_le _ (S j y) _).trans ((add_le_add ((S_lip j x y).trans h.gap) hs).trans ?_)
    norm_num

theorem finish (h : Near r e x y) {l u : ℝ} (hy : |y| ≤ l)
    (hu : e/10^18+l ≤ u) : |x| ≤ u := by
  rw [show x=x-y+y by ring]
  exact (abs_add_le ..).trans ((add_le_add h.gap hy).trans hu)
end Near

theorem radial : Near 2 1 (π/2) (Test.r:ℝ) := by
  constructor <;> rw [abs_le] <;> norm_num [Test.r] <;> constructor <;>
    linarith [Real.pi_lt_d20,Real.pi_gt_d20]

theorem alow {z : ℝ} (h : |z| ≤ 1) : |a z| ≤ 1 := by
  rw [abs_le] at h ⊢
  unfold a
  constructor <;> linarith

theorem v_near {z : ℝ} (h : |z| ≤ 1) :
    Near 2 1 (v (π/2) z) (v Test.r z) := by
  have hu : |(1-z)/2| ≤ 1 := by
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hh := radial.mul (Near.same hu)
  rw [v,v,mul_div_assoc,mul_div_assoc (Test.r:ℝ)]
  exact hh.relax (by norm_num) (by norm_num)

theorem g_near : Near 1 1 (g (π/2)) (g Test.r) := by
  have hh := radial.mul (Near.same (by norm_num : |(-1/2:ℝ)| ≤ 1/2))
  rw [show g (π/2)=π/2*(-1/2) by unfold g;ring,
      show g Test.r=(Test.r:ℝ)*(-1/2) by unfold g;ring]
  exact hh.relax (by norm_num) (by norm_num)

theorem b_near {z : ℝ} (h : |z| ≤ 1) :
    Near 2 1 (b (π/2) z) (b Test.r z) :=
  (radial.mul (Near.same h)).relax (by norm_num) (by norm_num)

theorem w_near {z : ℝ} (h : |z| ≤ 1) :
    Near 2 1 (w (π/2) z) (w Test.r z) :=
  ((Near.same (alow h)).mul (b_near h)).relax (by norm_num) (by norm_num)

#print axioms radial
#print axioms w_near
end
end Psi094.RS

