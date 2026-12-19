import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0871
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2900361216,2902458368]. -/
theorem ok :
    finalOK (runWide bank 1383 ⟨3188985922966177918619,3188987583016637399209,23956267464364,23956276408831,p0871,true⟩)
      3191292686122795218446 3191294347203779675579 23957062194049 23957071142612 = true := by decide +kernel

end Psi094.Range32.Chunks.C0871
