import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0335
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1776287744,1778384896]. -/
theorem ok :
    finalOK (runWide bank 847 ⟨1953047594982917579154,1953048776504027168552,23417167443434,23417174192445,p0335,true⟩)
      1955354671368419899819 1955355853683154966376 23418464800624 23418471553731 = true := by decide +kernel

end Psi094.Range32.Chunks.C0335
