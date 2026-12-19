module
public import Direct300.Kernel.SaddleDisc

@[expose] public section
open Complex Finset MeasureTheory
open scoped Real NNReal ENNReal
namespace Zeta.RiemannSiegel.HighOrder.Rule
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

def envelope (a : ℕ → ℂ) (x : ℝ) := ∑ k ∈ range 64, a k * (x:ℂ)^k

theorem power_bound {f : ℂ → ℂ} {c : ℝ}
    (hd : DifferentiableOn ℂ f (Metric.closedBall (c:ℂ) (1/32)))
    (hb : ∀ z ∈ Metric.closedBall (c:ℂ) (1/32), ‖f z‖ ≤ 1000) :
    ∃ a : ℕ → ℂ, ∀ x : ℝ, |x| ≤ 1 →
      ‖envelope a x - f ((c:ℂ) + (x:ℂ)/256)‖ ≤ 1/10^54 := by
  let R : ℝ≥0 := 1/32
  have hr : (R:ℝ) = 1/32 := by norm_num [R]
  have hd' : DifferentiableOn ℂ f (Metric.closedBall (c:ℂ) (R:ℝ)) := by rwa [hr]
  have hs := hd'.hasFPowerSeriesOnBall (by norm_num [R] : 0 < R)
  let P := cauchyPowerSeries f (c:ℂ) (R:ℝ)
  have avg : (2*π)⁻¹ * (∫ θ in 0..2*π, ‖f (circleMap c R θ)‖) ≤ 1000 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=2*π) (f:=fun θ => ‖f (circleMap c R θ)‖)
      (C:=1000) (fun θ _ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hb _ (Metric.sphere_subset_closedBall (by
          rw [← hr]; exact circleMap_mem_sphere _ (by positivity) _)))
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : 0 < 2*π)] at h
    exact (le_abs_self _).trans (h.trans (by linarith))
  refine ⟨fun k => P k (fun _ => (1/256:ℂ)),?_⟩
  intro x hx
  let y : ℂ := (x:ℂ)/256
  have hy : ‖y‖ ≤ 1/256 := by
    unfold y
    rw [norm_div,norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    gcongr
  have hball : y ∈ Metric.eball 0 (R:ℝ≥0∞) := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,← ENNReal.ofReal_coe_nnreal,hr]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (hy.trans_lt (by norm_num))
  have ht (k : ℕ) : ‖P k (fun _ => y)‖ ≤ 1000 * (1/8:ℝ)^k := by
    refine ((P k).le_opNorm _).trans ?_
    simp only [Finset.prod_const,card_univ,Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right (norm_cauchyPowerSeries_le f c R k) (by positivity)).trans
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul avg _ (by positivity) (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    rw [hr]
    norm_num
    linarith
  have h := norm_sub_le_of_geometric_bound_of_hasSum
    (by norm_num : (1:ℝ)/8 < 1) ht (hs.hasSum hball) 64
  have e : envelope (fun k => P k (fun _ => (1/256:ℂ))) x =
      ∑ k ∈ range 64, P k (fun _ => y) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have v := (P k).map_smul_univ (fun _ => (x:ℂ)) (fun _ => (1/256:ℂ))
    simp only [smul_eq_mul,Finset.prod_const,card_univ,Fintype.card_fin] at v
    rw [mul_comm,← v,show (x:ℂ)*(1/256:ℂ) = y by unfold y;ring]
  rw [e]
  exact h.trans (by norm_num)

def rule (f : ℝ → ℂ) : ℂ := ∑ i ∈ range 64, ((weight i:ℝ):ℂ) * f (node i)

theorem exact_rule (a : ℕ → ℂ) :
    rule (envelope a) = ∫ x in (-1:ℝ)..1, envelope a x := by
  unfold rule envelope
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    have h := congrArg Complex.ofReal (moment (mem_range.mp hk))
    push_cast at h
    rw [intervalIntegral.integral_const_mul]
    have e : (∫ x in (-1:ℝ)..1, (x:ℂ)^k) =
        ((1:ℂ)-(-1:ℂ)^(k+1))/((k:ℂ)+1) := by
      simp_rw [← Complex.ofReal_pow]
      rw [intervalIntegral.integral_ofReal,integral_pow]
      push_cast
      ring
    rw [e,← h,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by push_cast;ring)
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem rule_error {f : ℝ → ℂ} (hf : Continuous f) {a : ℕ → ℂ}
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖envelope a x - f x‖ ≤ 1/10^54) :
    ‖rule f - ∫ x in (-1:ℝ)..1, f x‖ ≤ 2/10^40 := by
  have h₁ : ‖rule (envelope a) - rule f‖ ≤ 10^14*(1/10^54) := by
    rw [rule,rule,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right mass (by positivity : (0:ℝ) ≤ 1/10^54))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ (range_node hi)) (abs_nonneg _)
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1)
    (f:=fun x => envelope a x - f x) (C:=1/10^54)
    (fun x hx => h x (by
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
      exact abs_le.mpr ⟨hx.1.le,hx.2⟩))
  have hc : Continuous (envelope a) := by unfold envelope;fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    ← exact_rule] at h₂
  have h₃ := norm_add_le (rule f-rule (envelope a))
    (rule (envelope a)-(∫ x in (-1:ℝ)..1, f x))
  rw [sub_add_sub_cancel] at h₃
  rw [norm_sub_rev] at h₁
  norm_num at h₂
  linarith

def middle (j : ℕ) : ℚ := -6 + (2*(j:ℚ)+1)/256
def edge (j : ℕ) : ℝ := -6 + j/128
def sample (j i : ℕ) : ℚ := (1/256:ℚ)*node i + middle j
def panel (f : ℝ → ℂ) (j : ℕ) :=
  (1/256:ℂ) * ∑ i ∈ range 64, ((weight i:ℝ):ℂ)*f (sample j i)
def gridSum (t : ℝ) (ν : ℕ) := ∑ j ∈ range 1536, panel (approx t ν) j

theorem panel_error {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) {j : ℕ} (hj : j < 1536) :
    ‖panel (approx t ν) j - ∫ w in edge j..edge (j+1), approx t ν w‖ ≤ (1/256)*(2/10^40) := by
  let c : ℝ := middle j
  have hc : |c| ≤ 6 := by
    have h' : (j:ℝ) ≤ 1535 := by exact_mod_cast (show j ≤ 1535 by omega)
    unfold c middle
    push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨a,ha⟩ := power_bound (smooth t ν) (fun _ hz => bounded ht hmax hs lo hi hc hz)
  let f := fun x : ℝ => approx t ν ((1/256)*x+c)
  have ef : ∀ x, f x = extension t ν ((c:ℂ)+(x:ℂ)/256) := by
    intro x
    unfold f
    rw [← at_real]
    congr 1
    push_cast
    ring
  have hf : Continuous f := (continuous_approx t ν).comp (by fun_prop : Continuous (fun x : ℝ => (1/256)*x+c))
  have r := rule_error hf (a:=a) (fun x hx => by rw [ef];exact ha x hx)
  have ep : panel (approx t ν) j = (1/256:ℂ)*rule f := by
    unfold panel rule f
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [sample,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  have ei : (∫ w in edge j..edge (j+1), approx t ν w) =
      (1/256:ℂ) * ∫ x in (-1:ℝ)..1, f x := by
    unfold f
    rw [intervalIntegral.integral_comp_mul_add _ (by norm_num : (1:ℝ)/256 ≠ 0),
      show 1/256*(-1)+c = edge j by unfold c middle edge;push_cast;ring,
      show 1/256*1+c = edge (j+1) by unfold c middle edge;push_cast;ring,
      Complex.real_smul]
    push_cast
    ring
  rw [ep,ei,← mul_sub,norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left r (by norm_num)

theorem grid_error {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) :
    ‖gridSum t ν - ∫ w in Set.Icc (-6:ℝ) 6, approx t ν w‖ ≤ 12/10^40 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (μ:=volume) (a:=edge) (n:=1536) (fun _ _ => (continuous_approx t ν).intervalIntegrable _ _)
  rw [show edge 0 = -6 by norm_num [edge],show edge 1536 = 6 by norm_num [edge],
    intervalIntegral.integral_of_le (by norm_num : (-6:ℝ) ≤ 6),← integral_Icc_eq_integral_Ioc] at h
  rw [gridSum,← h,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun _ hj => panel_error ht hmax hs lo hi (Finset.mem_range.mp hj))).trans ?_)
  norm_num

def contourSum (t : ℝ) (ν : ℕ) := saddleFactor t ν * ((1+I)*gridSum t ν)

theorem contour_error {t : ℝ} (ht : 0 < t) (hmax : t ≤ 40000000000)
    (hs : 8192 ≤ Real.sqrt (t/(2*π))) {ν : ℕ} (lo : (ν:ℝ) ≤ Real.sqrt (t/(2*π)))
    (hi : Real.sqrt (t/(2*π)) ≤ ν+1) :
    ‖contourIntegral (1/2+t*I) ((ν:ℝ)+1/2) - contourSum t ν‖ ≤ 1/10^38 := by
  have hg := grid_error ht hmax hs lo hi
  have hT : 1 ≤ t/(2*π) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8192) hs 2
    rw [Real.sq_sqrt (by positivity)] at h
    linarith
  have hF : ‖saddleFactor t ν‖ ≤ 1 := by
    rw [norm_saddleFactor ht]
    exact Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hb : ‖integralTerm t ν - contourSum t ν‖ ≤ 9/10^39 := by
    rw [norm_sub_rev,integralTerm,contourSum,← mul_sub,← mul_sub,norm_mul,norm_mul,norm_one_add_I]
    refine (mul_le_mul hF (mul_le_mul sqrt_two_le hg (norm_nonneg _) (by norm_num))
      (by positivity) zero_le_one).trans (by norm_num)
  have h := norm_add_le (contourIntegral (1/2+t*I) ((ν:ℝ)+1/2) - integralTerm t ν)
    (integralTerm t ν - contourSum t ν)
  rw [sub_add_sub_cancel] at h
  linarith [contour ht hmax hs lo hi]

#print axioms contour_error
end
end Zeta.RiemannSiegel.HighOrder.Rule
