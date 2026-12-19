import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0920
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3003121664,3005218816]. -/
theorem ok :
    finalOK (runWide bank 1432 ⟨3301958041154788391774,3301959752218697879234,23994549065981,23994558211152,p0920,true⟩)
      3304266377730596281687 3304268089746585934585 23995316611100 23995325760367 = true := by decide +kernel

end Psi094.Range32.Chunks.C0920
