import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1484
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4185915392
theorem step0 : Link 4185915392 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4185915392 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4185915392 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4185915392 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4185915392 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1996 (select marks 3) ⟨4602440006474541625819,4602442425817203741098,24359665972930,24359677428245,p1484,true⟩) 4604743226577724781884 4604745647302679743926 24360216690092 24360228149503 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1996 ⟨4602440006474541625819,4602442425817203741098,24359665972930,24359677428245,p1484,true⟩) 4604743226577724781884 4604745647302679743926 24360216690092 24360228149503 = true :=
  Parallel.done (i:=1996) mask leaf

end Psi094.Range32.Chunks.C1484
