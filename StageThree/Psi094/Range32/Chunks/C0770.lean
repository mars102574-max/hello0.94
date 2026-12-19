import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0770
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2688548864,2690646016]. -/
theorem ok :
    finalOK (runWide bank 1282 ⟨2956102256036053684357,2956103815973268253322,23872887663812,23872896194583,p0770,true⟩)
      2958407606580036447394 2958409167548848091666 23873744980631 23873753515498 = true := by decide +kernel

end Psi094.Range32.Chunks.C0770
