import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0392
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1895825408,1897922560]. -/
theorem ok :
    finalOK (runWide bank 904 ⟨2084468926214715275272,2084470153402189415148,23488777062749,23488784045232,p0392,true⟩)
      2086777991450007379055 2086779219443984081412 23489992662548 23489999649127 = true := by decide +kernel

end Psi094.Range32.Chunks.C0392
