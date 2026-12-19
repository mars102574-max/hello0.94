import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0744
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2634022912,2636120064]. -/
theorem ok :
    finalOK (runWide bank 1256 ⟨2896161526009100000263,2896163060787349399983,23850359508601,23850367932876,p0744,true⟩)
      2898459180546243845240 2898460716303598254940 23851234565427 23851242993798 = true := by decide +kernel

end Psi094.Range32.Chunks.C0744
