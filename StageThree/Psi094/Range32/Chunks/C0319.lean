import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0319
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1742733312,1744830464]. -/
theorem ok :
    finalOK (runWide bank 831 ⟨1916155478319035183107,1916156647169780305321,23396198796098,23396205479573,p0319,true⟩)
      1918462467163214338032 1918463636805169086776 23397521117538 23397527805109 = true := by decide +kernel

end Psi094.Range32.Chunks.C0319
