import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1398
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4005560320
theorem step0 : Link 4005560320 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4005560320 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4005560320 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4005560320 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4005560320 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1910 (select marks 3) ⟨4404173573726223835350,4404175867290381702932,24311241560408,24311252663467,p1398,true⟩) 4406474404588227801612 4406476699463710160072 24311817067890 24311828175045 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1910 ⟨4404173573726223835350,4404175867290381702932,24311241560408,24311252663467,p1398,true⟩) 4406474404588227801612 4406476699463710160072 24311817067890 24311828175045 = true :=
  Parallel.done (i:=1910) mask leaf

end Psi094.Range32.Chunks.C1398
