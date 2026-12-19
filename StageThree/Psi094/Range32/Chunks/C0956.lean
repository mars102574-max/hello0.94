import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0956
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3078619136,3080716288]. -/
theorem ok :
    finalOK (runWide bank 1468 ⟨3384982480400152987911,3384984229279016929605,24021848605021,24021857897648,p0956,true⟩)
      3387288541690409474901 3387290291658908513002 24022597333842 24022606630565 = true := by decide +kernel

end Psi094.Range32.Chunks.C0956
