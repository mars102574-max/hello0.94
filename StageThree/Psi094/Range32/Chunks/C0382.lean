import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0382
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1874853888,1876951040]. -/
theorem ok :
    finalOK (runWide bank 894 ⟨2061416777540038374020,2061417996664928370896,23476546570411,23476553511934,p0382,true⟩)
      2063722786475759809131 2063724006409424949978 23477775759961 23477782705580 = true := by decide +kernel

end Psi094.Range32.Chunks.C0382
