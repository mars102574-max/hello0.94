import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0011
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1096810496,1098907648]. -/
theorem ok :
    finalOK (runWide bank 523 ⟨1205972182443886904969,1205973115862707098486,22887072386244,22887077808150,p0011,true⟩)
      1208279213483572972473 1208280147655839601358 22889172694000 22889178120002 = true := by decide +kernel

end Psi094.Range32.Chunks.C0011
