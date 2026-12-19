import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0936
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3036676096,3038773248]. -/
theorem ok :
    finalOK (runWide bank 1448 ⟨3338841951192493273284,3338843678962292421552,24006765950699,24006775161406,p0936,true⟩)
      3341150550195289862754 3341152279041163782116 24007525017484 24007534232287 = true := by decide +kernel

end Psi094.Range32.Chunks.C0936
