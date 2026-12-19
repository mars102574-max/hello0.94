import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0707
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2556428288,2558525440]. -/
theorem ok :
    finalOK (runWide bank 1219 ⟨2810834140525001523757,2810835640657227864181,23817482853957,23817491126680,p0707,true⟩)
      2813140966952729194890 2813142467995664071433 23818384460359 23818392737178 = true := by decide +kernel

end Psi094.Range32.Chunks.C0707
