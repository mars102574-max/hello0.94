import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0833
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2820669440,2822766592]. -/
theorem ok :
    finalOK (runWide bank 1345 ⟨3101363838832472029939,3101365460605825838670,23925634013609,23925642802428,p0833,true⟩)
      3103671900375975840490 3103673523197026967868 23926451188360 23926459981275 = true := by decide +kernel

end Psi094.Range32.Chunks.C0833
