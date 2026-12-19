import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0211
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1516240896,1518338048]. -/
theorem ok :
    finalOK (runWide bank 723 ⟨1667130289558197927860,1667131374378187714336,23243124338776,23243130579882,p0211,true⟩)
      1669435059972253039316 1669436145559137050186 23244644048421 23244650293623 = true := by decide +kernel

end Psi094.Range32.Chunks.C0211
