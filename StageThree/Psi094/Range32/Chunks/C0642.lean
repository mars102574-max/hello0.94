import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0642
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2420113408,2422210560]. -/
theorem ok :
    finalOK (runWide bank 1154 ⟨2660931847330079299530,2660933287713341161232,23757233406088,23757241412571,p0642,true⟩)
      2663234967161972367964 2663236408481344774236 23758185774391 23758193784970 = true := by decide +kernel

end Psi094.Range32.Chunks.C0642
