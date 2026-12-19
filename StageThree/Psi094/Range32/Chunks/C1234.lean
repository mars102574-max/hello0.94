import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1234
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3661627392
theorem step0 : Link 3661627392 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3661627392 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3661627392 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3661627392 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3661627392 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1746 (select marks 3) ⟨4026012711793610342232,4026014786900258254091,24212532434781,24212542866096,p1234,true⟩) 4028316709378306886094 4028318785819249878339 24213161983879 24213172419290 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1746 ⟨4026012711793610342232,4026014786900258254091,24212532434781,24212542866096,p1234,true⟩) 4028316709378306886094 4028318785819249878339 24213161983879 24213172419290 = true :=
  Parallel.done (i:=1746) mask leaf

end Psi094.Range32.Chunks.C1234
