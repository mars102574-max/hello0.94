import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0374
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1858076672,1860173824]. -/
theorem ok :
    finalOK (runWide bank 886 ⟨2042979935342083255819,2042981148039593487107,23466663268361,23466670177116,p0374,true⟩)
      2045280655985310944029 2045281869481830457083 23467903550436 23467910463287 = true := by decide +kernel

end Psi094.Range32.Chunks.C0374
