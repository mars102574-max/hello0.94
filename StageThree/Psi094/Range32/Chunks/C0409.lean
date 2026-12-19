import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0409
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1931476992,1933574144]. -/
theorem ok :
    finalOK (runWide bank 921 ⟨2123667276441373363241,2123668517417320514365,23509261674932,23509268727047,p0409,true⟩)
      2125973381961739625149 2125974623758885913275 23510454849060 23510461905271 = true := by decide +kernel

end Psi094.Range32.Chunks.C0409
