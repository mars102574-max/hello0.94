import Opt.FastRS
import Opt.FastEndpoint

/-! Fixed Euler–Maclaurin parameters for 1100 ≤ t ≤ 2010. The head
has 1023 terms, and log(1024), 1/1024 and 1/sqrt(1024) are exact
consequences of log(2) and rational operations. -/
namespace Psi094.EM
open Complex Buthe Buthe.StageTwo Buthe.StageTwo.Opt Native Enclosure
set_option autoImplicit false
set_option maxHeartbeats 750000

def ctx (a : ThetaAnchor) : TailCtx where
  N := 1024
  M := 16
  invN := F128.ofRat false 1 1024
  logN := log2F.smul 10
  invSqrtN := F128.ofRat false 1 32
  u0 := a.u0
  invU0 := a.invU0
  logU0 := a.logU0
  tMin := 1100
  tMax := 2010
  phaseCoeff := 2^92
  emRem := 2^90

theorem ctx_valid {a : ThetaAnchor} (ha : a.Valid) : (ctx a).Valid := by
  refine ⟨by norm_num [ctx],by norm_num [ctx],by norm_num [ctx],by norm_num [ctx],?_,?_,?_,
    ha.1,?_,?_⟩
  · simpa [ctx,sfrac_false_div] using
      F128.ofRat_encloses (by decide : 0 < 1024) false (a:=1)
  · have hl : Real.log 1024 = (10:ℤ)*Real.log 2 := by
      rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
      norm_num
    simpa [ctx,hl] using F128.smul_encloses 10 log2F_encloses
  · have hs : Real.sqrt 1024 = 32 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    simpa [ctx,sfrac_false_div,hs] using
      F128.ofRat_encloses (by decide : 0 < 32) false (a:=1)
  · norm_num [ctx,Q,BITS]
  · norm_num [ctx,Q,BITS]

#print axioms ctx_valid
end Psi094.EM
