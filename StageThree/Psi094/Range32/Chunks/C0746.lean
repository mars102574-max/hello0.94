import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0746
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2638217216,2640314368]. -/
theorem ok :
    finalOK (runWide bank 1258 ⟨2900764718938191923895,2900766255678285805952,23852108926376,23852117358843,p0746,true⟩)
      2903069125261564169601 2903070662927571454277 23852982592557 23852991029120 = true := by decide +kernel

end Psi094.Range32.Chunks.C0746
