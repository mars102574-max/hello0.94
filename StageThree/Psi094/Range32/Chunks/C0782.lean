import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0782
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2713714688,2715811840]. -/
theorem ok :
    finalOK (runWide bank 1294 ⟨2983777915925974597828,2983779487490018736138,23883131608236,23883140188159,p0782,true⟩)
      2986084291197082495067 2986085863703281595747 23883980977711 23883989561730 = true := by decide +kernel

end Psi094.Range32.Chunks.C0782
