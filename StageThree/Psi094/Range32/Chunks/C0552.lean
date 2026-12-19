import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0552
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2231369728,2233466880]. -/
theorem ok :
    finalOK (runWide bank 1064 ⟨2453403181981197829497,2453404542885699099815,23667954597521,23667962235364,p0552,true⟩)
      2455702072842618453676 2455703434599231617905 23668987485720 23668995127659 = true := by decide +kernel

end Psi094.Range32.Chunks.C0552
