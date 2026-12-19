import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1156
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3498049536
theorem step0 : Link 3498049536 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3498049536 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3498049536 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3498049536 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3498049536 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1668 (select marks 3) ⟨3846137353166768766808,3846139331756811955169,24162282570936,24162292682763,p1156,true⟩) 3848440460780036422983 3848442440626567600356 24162941550684 24162951666607 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1668 ⟨3846137353166768766808,3846139331756811955169,24162282570936,24162292682763,p1156,true⟩) 3848440460780036422983 3848442440626567600356 24162941550684 24162951666607 = true :=
  Parallel.done (i:=1668) mask leaf

end Psi094.Range32.Chunks.C1156
