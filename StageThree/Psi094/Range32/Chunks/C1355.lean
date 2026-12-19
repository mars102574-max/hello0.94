import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1355
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3915382784
theorem step0 : Link 3915382784 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3915382784 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3915382784 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3915382784 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3915382784 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1867 (select marks 3) ⟨4305026298913032286876,4305028533312335393665,24286205369190,24286216296121,p1355,true⟩) 4307325732457916805711 4307327968134750275614 24286794128043 24286805059070 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1867 ⟨4305026298913032286876,4305028533312335393665,24286205369190,24286216296121,p1355,true⟩) 4307325732457916805711 4307327968134750275614 24286794128043 24286805059070 = true :=
  Parallel.done (i:=1867) mask leaf

end Psi094.Range32.Chunks.C1355
