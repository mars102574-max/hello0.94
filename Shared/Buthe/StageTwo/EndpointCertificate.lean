import Buthe.StageTwo.ZetaWindow
import Zeta.Zeros.IntervalRS
import Zeta.Certificate.Named

namespace Buthe.StageTwo.ZetaWindow

open Complex Set Zeta.Certificates

theorem hasZero_of_interior {b : Bracket} {a c : ℝ}
    (left : (q80 b.lo : ℝ) ≤ a) (right : c ≤ (q80 b.hi : ℝ))
    (witness : ∃ t ∈ Ioo a c, riemannZeta (1 / 2 + I * t) = 0) : HasZero b := by
  obtain ⟨t, ht, hz⟩ := witness
  exact ⟨1 / 2 + I * t, by simp, by simpa using left.trans_lt ht.1,
    by simpa using ht.2.trans_le right, hz⟩

theorem hasZero_of_em {b : Bracket} (interval : ZIntervalEM)
    (left : (q80 b.lo : ℝ) ≤ interval.fst) (right : interval.snd ≤ (q80 b.hi : ℝ))
    (cert : interval.Certificate) : HasZero b :=
  hasZero_of_interior left right (riemannZeta.exists_zero_of_zIntervalEM_certificate interval cert)

theorem hasZero_of_rs {b : Bracket} (interval : ZIntervalRS)
    (left : (q80 b.lo : ℝ) ≤ interval.fst) (right : interval.snd ≤ (q80 b.hi : ℝ))
    (cert : interval.Certified) : HasZero b :=
  hasZero_of_interior left right (riemannZeta.exists_zero_of_zIntervalRS_certified interval cert)

open Lean Meta Elab Tactic in
elab "em_sign_prec " precision:num : tactic => do
  let ty ← (← getMainGoal).getType
  let_expr LT.lt _ _ lhs _ := ty | throwError "expected a strict sign-change inequality"
  let_expr HMul.hMul _ _ _ _ a b := lhs | throwError "expected the product of two approximants"
  let proof ← BSN.hardySignChangeCore a b (some precision.getNat)
  liftMetaFinishingTactic (·.assign proof)

open Lean Meta Elab Tactic in
elab "em_error_prec " precision:num : tactic => do
  let ty ← (← getMainGoal).getType
  let_expr GT.gt _ _ lhs _ := ty | throwError "expected a strict error inequality"
  let_expr Norm.norm _ _ x := lhs | throwError "expected the norm of an approximant"
  let proof ← BSN.hardyErrOkFullSite (← BSN.resolveHardyZSite x "em_error_prec") (some precision.getNat)
  liftMetaFinishingTactic (·.assign proof)

macro "q80_em " lo:num hi:num " terms " m:num " cutoff " n:num " scale " d:num : tactic =>
  `(tactic|
    exact hasZero_of_em (b := ⟨$lo, $hi⟩)
      ({ fst := ($lo : ℝ) / 1208925819614629174706176,
         snd := ($hi : ℝ) / 1208925819614629174706176,
         fst_le_snd := by norm_num, fstCutoff := $n, sndCutoff := $n,
         fstBernoulli := $m, sndBernoulli := $m } : ZIntervalEM)
      (by norm_num [q80]) (by norm_num [q80])
      { fst_nonneg := by norm_num, fstCutoff_pos := by decide, sndCutoff_pos := by decide,
        fstBernoulli_pos := by decide, sndBernoulli_pos := by decide,
        is_sign_change := by em_sign_prec $d,
        fst_error := by em_error_prec $d, snd_error := by em_error_prec $d })

end Buthe.StageTwo.ZetaWindow
