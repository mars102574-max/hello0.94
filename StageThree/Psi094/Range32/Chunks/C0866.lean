import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0866
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2889875456,2891972608]. -/
theorem ok :
    finalOK (runWide bank 1378 ⟨3177459711827734714993,3177461366785231415618,23952285176476,23952294100463,p0866,true⟩)
      3179761935850009793248 3179763591879436067594 23953082788760 23953091716843 = true := by decide +kernel

end Psi094.Range32.Chunks.C0866
