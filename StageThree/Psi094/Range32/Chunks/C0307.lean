import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0307
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1717567488,1719664640]. -/
theorem ok :
    finalOK (runWide bank 819 ⟨1888493615187795453583,1888494774579965017286,23380205638969,23380212273292,p0307,true⟩)
      1890800769944513420016 1890801930123544708537 23381547323320 23381553961739 = true := by decide +kernel

end Psi094.Range32.Chunks.C0307
