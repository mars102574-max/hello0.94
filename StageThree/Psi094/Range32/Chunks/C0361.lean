import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0361
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1830813696,1832910848]. -/
theorem ok :
    finalOK (runWide bank 873 ⟨2013003576478012525685,2013004778744046648088,23450410977183,23450417832690,p0361,true⟩)
      2015306280924015243140 2015307483988919917584 23451669718021 23451676577624 = true := by decide +kernel

end Psi094.Range32.Chunks.C0361
