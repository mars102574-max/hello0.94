import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0337
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1780482048,1782579200]. -/
theorem ok :
    finalOK (runWide bank 849 ⟨1957665599157503903978,1957666782271173015173,23419760628809,23419767386012,p0337,true⟩)
      1959966701001479125204 1959967884907216326678 23421054931592 23421061692891 = true := by decide +kernel

end Psi094.Range32.Chunks.C0337
