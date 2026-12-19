import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0230
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1556086784,1558183936]. -/
theorem ok :
    finalOK (runWide bank 742 ⟨1710948721355378974919,1710949820789639256974,23271645662659,23271651981590,p0230,true⟩)
      1713254549242417924077 1713255649447188287623 23273126485036 23273132808063 = true := by decide +kernel

end Psi094.Range32.Chunks.C0230
