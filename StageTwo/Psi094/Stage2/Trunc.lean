import Opt.OSFFTSincTabQ48

/-! The 26-point bound with a larger Riemann-Siegel truncation index.
    For ν ≤ 80000, sqrt ν ≤ 283 and sqrt 70805 ≥ 266. -/
namespace Psi094.Stage2
open Buthe.Opt.OSFFTSincNarrow

theorem trunc_80000 {ν : ℕ} (hν : ν ≤ 80000) :
    2 * Real.sqrt (ν : ℝ) *
      (sincAliasErr (212 / 100) (45 / 100) + sincTruncErr 13 (212 / 100)) <
      120 / 10000000 := by
  set e := sincAliasErr (212 / 100) (45 / 100) + sincTruncErr 13 (212 / 100)
  have h0 := sinc_budget_3e10_26pt_lt
  have hu : Real.sqrt (ν : ℝ) ≤ 283 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (ν : ℝ) ≤ 80000 := by exact_mod_cast hν
    linarith
  have hl : 266 ≤ Real.sqrt (70805 : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rcases le_total e 0 with hn | hp
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (by norm_num)
  · have h1 := mul_le_mul_of_nonneg_right hu hp
    have h2 := mul_le_mul_of_nonneg_right hl hp
    change 2 * Real.sqrt 70805 * e < 111/10000000 at h0
    linarith

#print axioms trunc_80000
end Psi094.Stage2
