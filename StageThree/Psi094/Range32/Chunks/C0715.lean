import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0715
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2573205504,2575302656]. -/
theorem ok :
    finalOK (runWide bank 1227 ⟨2829291124391545191717,2829292631918471235173,23824675088500,23824683393991,p0715,true⟩)
      2831599528603303830065 2831601037044769989699 23825570818831 23825579128418 = true := by decide +kernel

end Psi094.Range32.Chunks.C0715
