import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0865
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2887778304,2889875456]. -/
theorem ok :
    finalOK (runWide bank 1377 ⟨3175155875725977818418,3175157529750333193372,23951486985157,23951495905048,p0865,true⟩)
      3177459711827734714993 3177461366785231415618 23952285176476 23952294100463 = true := by decide +kernel

end Psi094.Range32.Chunks.C0865
