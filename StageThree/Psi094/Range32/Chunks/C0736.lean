import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0736
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2617245696,2619342848]. -/
theorem ok :
    finalOK (runWide bank 1248 ⟨2877711281926526376669,2877712809143906053814,23843333869028,23843342260535,p0736,true⟩)
      2880016724489921783574 2880018252629355065528 23844214532962 23844222928565 = true := by decide +kernel

end Psi094.Range32.Chunks.C0736
