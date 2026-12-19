import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0356
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1820327936,1822425088]. -/
theorem ok :
    finalOK (runWide bank 868 ⟨2001476335121515598003,2001477533378084206271,23444095566277,23444102401304,p0356,true⟩)
      2003781467671921189600 2003782666731467566533 23445361553781 23445368392904 = true := by decide +kernel

end Psi094.Range32.Chunks.C0356
