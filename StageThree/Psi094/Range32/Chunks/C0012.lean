import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0012
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1098907648,1101004800]. -/
theorem ok :
    finalOK (runWide bank 524 ⟨1208279213483572972473,1208280147655839601358,22889172694000,22889178120002,p0012,true⟩)
      1210584693614811326554 1210585628539960043045 22891268997344 22891274427442 = true := by decide +kernel

end Psi094.Range32.Chunks.C0012
