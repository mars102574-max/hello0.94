import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0528
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2181038080,2183135232]. -/
theorem ok :
    finalOK (runWide bank 1040 ⟨2398079319545817656153,2398080659874948921013,23642869643829,23642877183368,p0528,true⟩)
      2400376803716460895036 2400378144898112032177 23643926356531 23643933900166 = true := by decide +kernel

end Psi094.Range32.Chunks.C0528
