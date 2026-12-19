import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0032
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1140850688,1142947840]. -/
theorem ok :
    finalOK (runWide bank 544 ⟨1254379157107466638431,1254380106326836234947,22930357685557,22930363193479,p0032,true⟩)
      1256678118391723699183 1256679068361181614760 22932376989450 22932382501468 = true := by decide +kernel

end Psi094.Range32.Chunks.C0032
