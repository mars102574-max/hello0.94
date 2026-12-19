import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0410
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1933574144,1935671296]. -/
theorem ok :
    finalOK (runWide bank 922 ⟨2125973381961739625149,2125974623758885913275,23510454849060,23510461905271,p0410,true⟩)
      2128281050366908136058 2128282292982390187428 23511646729770 23511653790077 = true := by decide +kernel

end Psi094.Range32.Chunks.C0410
