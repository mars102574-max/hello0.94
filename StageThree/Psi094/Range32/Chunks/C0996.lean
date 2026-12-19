import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0996
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3162505216
theorem step0 : Link 3162505216 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3162505216 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3162505216 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3162505216 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3162505216 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1508 (select marks 3) ⟨3477202288465357699566,3477204080962582700967,24051407056576,24051416513043,p0996,true⟩) 3479508600699447301268 3479510394389045596322 24052135931725 24052145392288 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1508 ⟨3477202288465357699566,3477204080962582700967,24051407056576,24051416513043,p0996,true⟩) 3479508600699447301268 3479510394389045596322 24052135931725 24052145392288 = true :=
  Parallel.done (i:=1508) mask leaf

end Psi094.Range32.Chunks.C0996
