import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1240
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3674210304
theorem step0 : Link 3674210304 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3674210304 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3674210304 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3674210304 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3674210304 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1752 (select marks 3) ⟨4039853766148149189125,4039855848590635796631,24216304333706,24216314789597,p1240,true⟩) 4042163510600019316608 4042165594529030415931 24216931727414 24216942187401 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1752 ⟨4039853766148149189125,4039855848590635796631,24216304333706,24216314789597,p1240,true⟩) 4042163510600019316608 4042165594529030415931 24216931727414 24216942187401 = true :=
  Parallel.done (i:=1752) mask leaf

end Psi094.Range32.Chunks.C1240
