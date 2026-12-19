import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0924
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3011510272,3013607424]. -/
theorem ok :
    finalOK (runWide bank 1436 ⟨3311180275908118362689,3311181991061153908532,23997616036818,23997625198373,p0924,true⟩)
      3313485943595694427244 3313487659757963599030 23998381444660 23998390610311 = true := by decide +kernel

end Psi094.Range32.Chunks.C0924
