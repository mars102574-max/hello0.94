import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0849
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2854223872,2856321024]. -/
theorem ok :
    finalOK (runWide bank 1361 ⟨3138259001776661251574,3138260639635534573214,23938636483678,23938645338033,p0849,true⟩)
      3140565360730550564291 3140566999605706936861 23939444055171 23939452913622 = true := by decide +kernel

end Psi094.Range32.Chunks.C0849
