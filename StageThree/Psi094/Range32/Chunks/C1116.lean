import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1116
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3414163456
theorem step0 : Link 3414163456 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3414163456 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3414163456 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3414163456 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3414163456 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1628 (select marks 3) ⟨3753880505590859364664,3753882436319225690755,24135594179701,24135604127688,p1116,true⟩) 3756186814429606654961 3756188746378855227532 24136269345699 24136279297782 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1628 ⟨3753880505590859364664,3753882436319225690755,24135594179701,24135604127688,p1116,true⟩) 3756186814429606654961 3756188746378855227532 24136269345699 24136279297782 = true :=
  Parallel.done (i:=1628) mask leaf

end Psi094.Range32.Chunks.C1116
