import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0745
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2636120064,2638217216]. -/
theorem ok :
    finalOK (runWide bank 1257 ⟨2898459180546243845240,2898460716303598254940,23851234565427,23851242993798,p0745,true⟩)
      2900764718938191923895 2900766255678285805952 23852108926376 23852117358843 = true := by decide +kernel

end Psi094.Range32.Chunks.C0745
