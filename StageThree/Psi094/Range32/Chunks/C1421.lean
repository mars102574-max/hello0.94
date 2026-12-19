import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1421
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 4053794816
theorem step0 : Link 4053794816 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4053794816 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4053794816 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4053794816 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4053794816 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1933 (select marks 3) ⟨4457190281971798196972,4457192610184357162446,24324402613063,24324413810330,p1421,true⟩) 4459496347328674172250 4459498676873050979944 24324971274548 24324982475911 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1933 ⟨4457190281971798196972,4457192610184357162446,24324402613063,24324413810330,p1421,true⟩) 4459496347328674172250 4459498676873050979944 24324971274548 24324982475911 = true :=
  Parallel.done (i:=1933) mask leaf

end Psi094.Range32.Chunks.C1421
