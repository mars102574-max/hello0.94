import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0276
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1652555776,1654652928]. -/
theorem ok :
    finalOK (runWide bank 788 ⟨1817007281539128606160,1817008416647480125152,23337779943502,23337786450849,p0276,true⟩)
      1819308011916732926361 1819309147801030108411 23339174376521 23339180887964 = true := by decide +kernel

end Psi094.Range32.Chunks.C0276
