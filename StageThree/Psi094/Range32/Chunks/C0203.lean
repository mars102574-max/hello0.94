import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0203
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1499463680,1501560832]. -/
theorem ok :
    finalOK (runWide bank 715 ⟨1648690432635116372069,1648691511300139898030,23230890445677,23230896654015,p0203,true⟩)
      1650996139890180157565 1650997219322010176331 23232427147273 23232433359707 = true := by decide +kernel

end Psi094.Range32.Chunks.C0203
