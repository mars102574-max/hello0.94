import Psi094.Tail.Count
import Psi094.Shard.Seal

/- Extend a shard independently of any stored zero coordinates or previous shard.
   The two buffer sheets are used only for Turing integrals.
   They are never counted as target rows. -/
namespace DirectCertificate
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt
open Buthe.Opt.Stage2TopWindowGlue Psi094.Shard
open Native Enclosure
set_option maxHeartbeats 3000000
set_option maxRecDepth 262144
set_option autoImplicit false

abbrev den : Nat := 2^20
variable {x a b y n m w i j : Nat} {ps : Data} {ts : List TuringStep}

theorem lower (s : Sheet x a m w ps)
    (sub : checkStepsGainsSubseq ts ps = true)
    (ok : checkTuringLowerGains (Psi094.Tail.anchor i j) den (x*den) (a*den) n ts = true) :
    n ≤ ZetaWindow.count 0 (a:ℝ) := by
  have h := checkTuringLowerGains_sound (Psi094.Tail.anchor_valid i j)
    (fun st hst g hg => s.roots g (checkStepsGainsSubseq_sound sub st hst g hg)) ok
  have hh : ((a*den:Nat):ℝ)/(den:ℝ) = a := by
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by norm_num [den])]
  rw [hh] at h
  exact_mod_cast h.trans (ZetaWindow.open_prefix_le_count _)

theorem upper (s : Sheet b y m w ps)
    (sub : checkStepsGainsSubseq ts ps = true)
    (ok : checkTuringUpperGains (Psi094.Tail.anchor i j) den (b*den+1) n ts = true) :
    ZetaWindow.count 0 (b:ℝ) ≤ n := by
  have h := checkTuringUpperGains_sound (Psi094.Tail.anchor_valid i j)
    (fun st hst g hg => s.roots g (checkStepsGainsSubseq_sound sub st hst g hg)) ok
  have hh : (b:ℝ) < ((b*den+1:Nat):ℝ)/(den:ℝ) := by
    apply (lt_div_iff₀ (by norm_num [den] : (0:ℝ)<(den:ℝ))).mpr
    push_cast
    linarith
  exact_mod_cast (ZetaWindow.count_prefix_le_N hh).trans h

#print axioms lower
#print axioms upper
end DirectCertificate
