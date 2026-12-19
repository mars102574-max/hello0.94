import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0722
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2587885568,2589982720]. -/
theorem ok :
    finalOK (runWide bank 1234 ⟨2845434437869929039630,2845435951927522868304,23830929930564,23830938264727,p0722,true⟩)
      2847741156107088425672 2847742671110794155656 23831820581812 23831828920071 = true := by decide +kernel

end Psi094.Range32.Chunks.C0722
