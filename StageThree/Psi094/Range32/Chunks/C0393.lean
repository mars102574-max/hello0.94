import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0393
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1897922560,1900019712]. -/
theorem ok :
    finalOK (runWide bank 905 ⟨2086777991450007379055,2086779219443984081412,23489992662548,23489999649127,p0393,true⟩)
      2089089760047232636286 2089090988855423926701 23491206919881 23491213910556 = true := by decide +kernel

end Psi094.Range32.Chunks.C0393
