import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0134
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1354760192,1356857344]. -/
theorem ok :
    finalOK (runWide bank 646 ⟨1489575432557769980822,1489576458682052862118,23119308831492,23119314757206,p0134,true⟩)
      1491886234445286652472 1491887261328214178885 23121009543573 23121015473383 = true := by decide +kernel

end Psi094.Range32.Chunks.C0134
