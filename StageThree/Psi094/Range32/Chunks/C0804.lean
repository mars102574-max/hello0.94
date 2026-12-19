import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0804
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2759852032,2761949184]. -/
theorem ok :
    finalOK (runWide bank 1316 ⟨3034481477107317454368,3034483070082534909577,23901667826061,23901676496096,p0804,true⟩)
      3036783498863361354320 3036785092861764884005 23902503001692 23902511675823 = true := by decide +kernel

end Psi094.Range32.Chunks.C0804
