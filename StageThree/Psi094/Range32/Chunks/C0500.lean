import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0500
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2122317824,2124414976]. -/
theorem ok :
    finalOK (runWide bank 1012 ⟨2333526128414442685878,2333527444946639229785,23612861673011,23612869097862,p0500,true⟩)
      2335825956042984012217 2335827273416784512897 23613947608472 23613955037419 = true := by decide +kernel

end Psi094.Range32.Chunks.C0500
