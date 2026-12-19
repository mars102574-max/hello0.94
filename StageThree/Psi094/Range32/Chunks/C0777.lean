import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0777
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2703228928,2705326080]. -/
theorem ok :
    finalOK (runWide bank 1289 ⟨2972248764071658434187,2972250330833599715474,23878874890815,23878883450258,p0777,true⟩)
      2974551743552473624284 2974553311253085312865 23879727553705 23879736117244 = true := by decide +kernel

end Psi094.Range32.Chunks.C0777
