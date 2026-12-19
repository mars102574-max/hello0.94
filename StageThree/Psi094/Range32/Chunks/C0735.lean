import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0735
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2615148544,2617245696]. -/
theorem ok :
    finalOK (runWide bank 1247 ⟨2875404648958499242457,2875406175226508290494,23842452499149,23842460886560,p0735,true⟩)
      2877711281926526376669 2877712809143906053814 23843333869028 23843342260535 = true := by decide +kernel

end Psi094.Range32.Chunks.C0735
