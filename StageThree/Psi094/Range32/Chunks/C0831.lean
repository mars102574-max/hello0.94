import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0831
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2816475136,2818572288]. -/
theorem ok :
    finalOK (runWide bank 1343 ⟨3096745643612554270785,3096747263332712696872,23923997839811,23924006620438,p0831,true⟩)
      3099054169444094938479 3099055790210674352239 23924816231059 23924825015782 = true := by decide +kernel

end Psi094.Range32.Chunks.C0831
