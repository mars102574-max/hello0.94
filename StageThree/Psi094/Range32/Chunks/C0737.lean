import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0737
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2619342848,2621440000]. -/
theorem ok :
    finalOK (runWide bank 1249 ⟨2880016724489921783574,2880018252629355065528,23844214532962,23844222928565,p0737,true⟩)
      2882326973383365409512 2882328502502162023044 23845094492080 23845102891779 = true := by decide +kernel

end Psi094.Range32.Chunks.C0737
