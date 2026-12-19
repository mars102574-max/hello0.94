import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0371
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1851785216,1853882368]. -/
theorem ok :
    finalOK (runWide bank 883 ⟨2036057095944237375631,2036058306227928710064,23462934005416,23462940901883,p0371,true⟩)
      2038359163895583333037 2038360374983312231830 23464178499012 23464185399575 = true := by decide +kernel

end Psi094.Range32.Chunks.C0371
