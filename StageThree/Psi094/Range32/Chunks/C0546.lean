import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0546
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2218786816,2220883968]. -/
theorem ok :
    finalOK (runWide bank 1058 ⟨2439564322166602573787,2439565677887076175182,23661736808563,23661744421830,p0546,true⟩)
      2441876018033095312786 2441877374626967105465 23662775551601 23662783168964 = true := by decide +kernel

end Psi094.Range32.Chunks.C0546
