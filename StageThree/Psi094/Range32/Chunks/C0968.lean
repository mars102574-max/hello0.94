import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C0968
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3103784960
theorem step0 : Link 3103784960 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3103784960 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3103784960 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3103784960 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3103784960 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1480 (select marks 3) ⟨3412630549075056952860,3412632311007230988107,24030799874696,24030809216475,p0968,true⟩) 3414931757912401926138 3414933520950027747554 24031542534769 24031551880644 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1480 ⟨3412630549075056952860,3412632311007230988107,24030799874696,24030809216475,p0968,true⟩) 3414931757912401926138 3414933520950027747554 24031542534769 24031551880644 = true :=
  Parallel.done (i:=1480) mask leaf

end Psi094.Range32.Chunks.C0968
