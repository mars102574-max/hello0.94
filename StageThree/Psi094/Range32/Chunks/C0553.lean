import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0553
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2233466880,2235564032]. -/
theorem ok :
    finalOK (runWide bank 1065 ⟨2455702072842618453676,2455703434599231617905,23668987485720,23668995127659,p0553,true⟩)
      2458011553537754802661 2458012916159638549082 23670019404531 23670027050566 = true := by decide +kernel

end Psi094.Range32.Chunks.C0553
