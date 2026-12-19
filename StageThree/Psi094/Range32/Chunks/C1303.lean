import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1303
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3806330880
theorem step0 : Link 3806330880 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3806330880 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3806330880 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3806330880 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3806330880 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1815 (select marks 3) ⟨4185135638410480378351,4185137803479426809404,24255147152780,24255157866719,p1303,true⟩) 4187443532237520894706 4187445698549478814445 24255752775090 24255763493125 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1815 ⟨4185135638410480378351,4185137803479426809404,24255147152780,24255157866719,p1303,true⟩) 4187443532237520894706 4187445698549478814445 24255752775090 24255763493125 = true :=
  Parallel.done (i:=1815) mask leaf

end Psi094.Range32.Chunks.C1303
