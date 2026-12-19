import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0437
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1990197248,1992294400]. -/
theorem ok :
    finalOK (runWide bank 949 ⟨2188238145409079376541,2188239409451930083322,23542190632886,23542197799689,p0437,true⟩)
      2190542841293443083473 2190544106167608194255 23543348621156 23543355792055 = true := by decide +kernel

end Psi094.Range32.Chunks.C0437
