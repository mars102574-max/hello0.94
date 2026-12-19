import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0336
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1778384896,1780482048]. -/
theorem ok :
    finalOK (runWide bank 848 ⟨1955354671368419899819,1955355853683154966376,23418464800624,23418471553731,p0336,true⟩)
      1957665599157503903978 1957666782271173015173 23419760628809 23419767386012 = true := by decide +kernel

end Psi094.Range32.Chunks.C0336
