import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1118
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3418357760
theorem step0 : Link 3418357760 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3418357760 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3418357760 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3418357760 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3418357760 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1630 (select marks 3) ⟨3758495963486232191257,3758497896658323828898,24136944097350,24136954053529,p1118,true⟩) 3760800615169095053069 3760802549563250512286 24137618435171 24137628395446 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1630 ⟨3758495963486232191257,3758497896658323828898,24136944097350,24136954053529,p1118,true⟩) 3760800615169095053069 3760802549563250512286 24137618435171 24137628395446 = true :=
  Parallel.done (i:=1630) mask leaf

end Psi094.Range32.Chunks.C1118
