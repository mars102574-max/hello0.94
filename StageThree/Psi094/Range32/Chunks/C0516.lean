import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0516
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2155872256,2157969408]. -/
theorem ok :
    finalOK (runWide bank 1028 ⟨2370405265543330430416,2370406595607648082829,23630109235610,23630116725997,p0516,true⟩)
      2372707599134954624159 2372708930064324683803 23631178277522 23631185772005 = true := by decide +kernel

end Psi094.Range32.Chunks.C0516
