import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0723
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2589982720,2592079872]. -/
theorem ok :
    finalOK (runWide bank 1235 ⟨2847741156107088425672,2847742671110794155656,23831820581812,23831828920071,p0723,true⟩)
      2850052456800245133437 2850053972748638222004 23832710512172 23832718854527 = true := by decide +kernel

end Psi094.Range32.Chunks.C0723
