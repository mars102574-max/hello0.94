import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0905
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2971664384,2973761536]. -/
theorem ok :
    finalOK (runWide bank 1417 ⟨3267380995864886685089,3267382691112562457632,23982971124422,23982980208153,p0905,true⟩)
      3269684069820182228976 3269685766119807821520 23983746791738 23983755879565 = true := by decide +kernel

end Psi094.Range32.Chunks.C0905
