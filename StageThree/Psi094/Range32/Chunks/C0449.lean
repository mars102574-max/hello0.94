import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0449
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2015363072,2017460224]. -/
theorem ok :
    finalOK (runWide bank 961 ⟨2215924411048078870637,2215925685010365184808,23556006643921,23556013859876,p0449,true⟩)
      2218232248922138110967 2218233523711303753239 23557150179877 23557157399928 = true := by decide +kernel

end Psi094.Range32.Chunks.C0449
