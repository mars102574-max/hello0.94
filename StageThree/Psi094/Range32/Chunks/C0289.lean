import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0289
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1679818752,1681915904]. -/
theorem ok :
    finalOK (runWide bank 801 ⟨1846978417769624601202,1846979563031160254646,23355771073024,23355777633619,p0289,true⟩)
      1849283092866965062836 1849284238910437322288 23357142888856 23357149453547 = true := by decide +kernel

end Psi094.Range32.Chunks.C0289
