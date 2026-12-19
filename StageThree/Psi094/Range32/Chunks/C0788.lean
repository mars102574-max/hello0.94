import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0788
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2726297600,2728394752]. -/
theorem ok :
    finalOK (runWide bank 1300 ⟨2997611532314500430785,2997613109704993207549,23888218010766,23888226615265,p0788,true⟩)
      2999903874249262189496 2999905452579013641917 23889063461565 23889072070160 = true := by decide +kernel

end Psi094.Range32.Chunks.C0788
