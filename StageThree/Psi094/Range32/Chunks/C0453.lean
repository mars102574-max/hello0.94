import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0453
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2023751680,2025848832]. -/
theorem ok :
    finalOK (runWide bank 965 ⟨2225142204348912854655,2225143481626423494509,23560573669051,23560580901390,p0453,true⟩)
      2227448722385758096266 2227450000491005027440 23561712467398 23561719703833 = true := by decide +kernel

end Psi094.Range32.Chunks.C0453
