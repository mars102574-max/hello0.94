import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0370
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1849688064,1851785216]. -/
theorem ok :
    finalOK (runWide bank 882 ⟨2033752064679978373795,2033753274161549216807,23461688101624,23461694993995,p0370,true⟩)
      2036057095944237375631 2036058306227928710064 23462934005416 23462940901883 = true := by decide +kernel

end Psi094.Range32.Chunks.C0370
