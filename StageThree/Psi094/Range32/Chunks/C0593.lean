import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0593
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2317352960,2319450112]. -/
theorem ok :
    finalOK (runWide bank 1105 ⟨2547977185484586215210,2547978582190401410862,23709526984386,23709534790165,p0593,true⟩)
      2550269387599188015671 2550270785167102975902 23710521565445 23710529375320 = true := by decide +kernel

end Psi094.Range32.Chunks.C0593
