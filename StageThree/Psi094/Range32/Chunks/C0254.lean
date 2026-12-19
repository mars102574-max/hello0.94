import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0254
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1606418432,1608515584]. -/
theorem ok :
    finalOK (runWide bank 766 ⟨1766283304611596296975,1766284422618790149174,23306646296819,23306652714054,p0254,true⟩)
      1768590092470991293176 1768591211254209314280 23308080752816 23308087174147 = true := by decide +kernel

end Psi094.Range32.Chunks.C0254
