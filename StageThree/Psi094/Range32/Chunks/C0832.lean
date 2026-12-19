import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0832
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2818572288,2820669440]. -/
theorem ok :
    finalOK (runWide bank 1344 ⟨3099054169444094938479,3099055790210674352239,23924816231059,23924825015782,p0832,true⟩)
      3101363838832472029939 3101365460605825838670 23925634013609 23925642802428 = true := by decide +kernel

end Psi094.Range32.Chunks.C0832
