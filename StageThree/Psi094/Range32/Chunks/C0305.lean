import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0305
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1713373184,1715470336]. -/
theorem ok :
    finalOK (runWide bank 817 ⟨1883881222660121818071,1883882380479930133529,23377517348655,23377523974786,p0305,true⟩)
      1886182723702059957753 1886183882307666998988 23378862315419 23378868945646 = true := by decide +kernel

end Psi094.Range32.Chunks.C0305
