import Psi094.Interp.Rounding

/-! A single budget for rounding, error of all the samples, and the analytic
transfer estimate. The transfer estimate is independent of the sample errors. -/
namespace Psi094.Interp
open Finset Buthe.StageTwo.Opt.OSBridge Buthe.StageTwo.Opt.OSKernel
open Buthe.Opt.OSFFTSincNarrow
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem transfer_budget {p : ℤ} (hp : |pref p| ≤ 1/400000) :
    570 * (|pref p| * (|gap| * 6)^15 * 6) ≤ 13990 / Q48R := by
  rw [gap_value,abs_of_pos (by norm_num : (0:ℝ) < 3/64)]
  have h : (570:ℝ) * (1/400000 * (3/64 * 6)^15 * 6) ≤ 13990 / Q48R := by
    norm_num [Q48R,Q48]
  exact le_trans (by gcongr) h

theorem round_budget (eps : ℕ) :
    2 / Q48R + (7/4 * ((eps:ℝ) / Q48R) + 13990 / Q48R) ≤
      (allowance eps:ℝ) / Q48R := by
  have ha := (nat_shiftRight_bounds (Nat.mul 7 eps) 2).2
  change (((7*eps:ℕ):ℝ)) / ((2^2:ℕ):ℝ) < ((Nat.shiftRight (Nat.mul 7 eps) 2 : ℕ):ℝ)+1 at ha
  push_cast at ha
  unfold allowance
  rw [nat_add_eq,Nat.cast_add,Nat.cast_ofNat]
  have hQ := Q48R_pos
  field_simp
  linarith

private lemma triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem accurate {ν o eps : ℕ} {p : ℤ} {v : ℕ → ℤ} {s : List CN48} {z : CN48}
    (hν : 1 ≤ ν) (hu : ν ≤ 80000)
    (hok : accepts o p v s z = true) (t : ℝ)
    (hs : ∀ i ∈ range 16, ‖samples s i -
      centeredMainPoly ν (t + offset (shift o) gap i)‖ ≤ (eps:ℝ) / Q48R) :
    ‖cn48Val z - centeredMainPoly ν t‖ ≤ (allowance eps:ℝ) / Q48R := by
  obtain ⟨_,hw,hr⟩ := accepts_sound hok
  have h1 := perturbed (n:=15) (c:=coeff v) (f:=samples s)
    (g:=fun i => centeredMainPoly ν (t+offset (shift o) gap i)) hs
  have h2 := centered_error hν hu hw.weights t
  refine le_trans ?_ (round_budget eps)
  refine (triangle _ (weighted 15 (coeff v) (samples s)) _).trans (add_le_add hr ?_)
  refine (triangle _ (weighted 15 (coeff v)
    (fun i => centeredMainPoly ν (t+offset (shift o) gap i))) _).trans (add_le_add ?_ ?_)
  · exact h1.trans (mul_le_mul_of_nonneg_right hw.size (div_nonneg (Nat.cast_nonneg _) Q48R_pos.le))
  · exact h2.trans (transfer_budget hw.err)

#print axioms accurate
end
end Psi094.Interp
