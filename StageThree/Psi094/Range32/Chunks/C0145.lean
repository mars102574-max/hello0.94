import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0145
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1377828864,1379926016]. -/
theorem ok :
    finalOK (runWide bank 657 ⟨1514938332281230207075,1514939366737898485576,23137873526222,23137879496992,p0145,true⟩)
      1517242577617200969158 1517243612831459056949 23139545785232 23139551760098 = true := by decide +kernel

end Psi094.Range32.Chunks.C0145
