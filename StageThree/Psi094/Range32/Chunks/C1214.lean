import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1214
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3619684352
theorem step0 : Link 3619684352 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3619684352 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3619684352 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3619684352 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3619684352 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1726 (select marks 3) ⟨3979877290301462182929,3979879340706576780137,24199865157653,24199875507048,p1214,true⟩) 3982189085290565199555 3982191137012696735160 24200501999561 24200512353052 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1726 ⟨3979877290301462182929,3979879340706576780137,24199865157653,24199875507048,p1214,true⟩) 3982189085290565199555 3982191137012696735160 24200501999561 24200512353052 = true :=
  Parallel.done (i:=1726) mask leaf

end Psi094.Range32.Chunks.C1214
