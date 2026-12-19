import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0212
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1518338048,1520435200]. -/
theorem ok :
    finalOK (runWide bank 724 ⟨1669435059972253039316,1669436145559137050186,23244644048421,23244650293623,p0212,true⟩)
      1671745118152780082741 1671746204508477797165 23246161661363 23246167910662 = true := by decide +kernel

end Psi094.Range32.Chunks.C0212
