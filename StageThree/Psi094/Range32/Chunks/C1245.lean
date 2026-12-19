import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1245
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3684696064
theorem step0 : Link 3684696064 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3684696064 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3684696064 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3684696064 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3684696064 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1757 (select marks 3) ⟨4051385540395610160507,4051387629553832590902,24219437728368,24219448204739,p1245,true⟩) 4053684588024906756557 4053686678380965657850 24220063337171 24220073817638 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1757 ⟨4051385540395610160507,4051387629553832590902,24219437728368,24219448204739,p1245,true⟩) 4053684588024906756557 4053686678380965657850 24220063337171 24220073817638 = true :=
  Parallel.done (i:=1757) mask leaf

end Psi094.Range32.Chunks.C1245
