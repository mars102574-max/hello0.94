import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0133
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1352663040,1354760192]. -/
theorem ok :
    finalOK (runWide bank 645 ⟨1487264037758315243539,1487265063123745046889,23117605484682,23117611406300,p0133,true⟩)
      1489575432557769980822 1489576458682052862118 23119308831492 23119314757206 = true := by decide +kernel

end Psi094.Range32.Chunks.C0133
