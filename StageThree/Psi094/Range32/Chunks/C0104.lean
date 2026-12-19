import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0104
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1291845632,1293942784]. -/
theorem ok :
    finalOK (runWide bank 616 ⟨1420399529712084005305,1420400533152339871602,23067024327621,23067030130455,p0104,true⟩)
      1422702065200595533098 1422703069394177665285 23068807799691 23068813606621 = true := by decide +kernel

end Psi094.Range32.Chunks.C0104
