import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0169
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1428160512,1430257664]. -/
theorem ok :
    finalOK (runWide bank 681 ⟨1570269984351547460311,1570271037052502311303,23177322063440,23177328132514,p0169,true⟩)
      1572580206415794401224 1572581259879362835471 23178935431263 23178941504433 = true := by decide +kernel

end Psi094.Range32.Chunks.C0169
