import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0855
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2866806784,2868903936]. -/
theorem ok :
    finalOK (runWide bank 1367 ⟨3152098931209337888091,3152100574955933195823,23943473039277,23943481918208,p0855,true⟩)
      3154404510836107647175 3154406155602402610514 23944277067481 23944285950508 = true := by decide +kernel

end Psi094.Range32.Chunks.C0855
