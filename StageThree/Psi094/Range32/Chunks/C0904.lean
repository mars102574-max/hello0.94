import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0904
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2969567232,2971664384]. -/
theorem ok :
    finalOK (runWide bank 1416 ⟨3265081102153019195103,3265082796297569515200,23982194909506,23982203989141,p0904,true⟩)
      3267380995864886685089 3267382691112562457632 23982971124422 23982980208153 = true := by decide +kernel

end Psi094.Range32.Chunks.C0904
