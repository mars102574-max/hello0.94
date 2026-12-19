import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0214
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1522532352,1524629504]. -/
theorem ok :
    finalOK (runWide bank 726 ⟨1674051352036391532693,1674052439159799961172,23247677182639,23247683436034,p0214,true⟩)
      1676357747748054747624 1676358835639759836681 23249190617850 23249196875341 = true := by decide +kernel

end Psi094.Range32.Chunks.C0214
