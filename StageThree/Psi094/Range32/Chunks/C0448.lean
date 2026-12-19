import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0448
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2013265920,2015363072]. -/
theorem ok :
    finalOK (runWide bank 960 ⟨2213612256854486020076,2213613529988675236511,23554861917393,23554869129252,p0448,true⟩)
      2215924411048078870637 2215925685010365184808 23556006643921 23556013859876 = true := by decide +kernel

end Psi094.Range32.Chunks.C0448
