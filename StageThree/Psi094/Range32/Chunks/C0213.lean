import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0213
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1520435200,1522532352]. -/
theorem ok :
    finalOK (runWide bank 725 ⟨1671745118152780082741,1671746204508477797165,23246161661363,23246167910662,p0213,true⟩)
      1674051352036391532693 1674052439159799961172 23247677182639 23247683436034 = true := by decide +kernel

end Psi094.Range32.Chunks.C0213
