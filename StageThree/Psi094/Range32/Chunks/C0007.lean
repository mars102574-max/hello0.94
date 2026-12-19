import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0007
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1088421888,1090519040]. -/
theorem ok :
    finalOK (runWide bank 519 ⟨1196746905409871448661,1196747835815324086363,22878630803203,22878636208725,p0007,true⟩)
      1199051759582875986471 1199052690741274485152 22880747282774 22880752692392 = true := by decide +kernel

end Psi094.Range32.Chunks.C0007
