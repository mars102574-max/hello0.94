import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0478
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2076180480,2078277632]. -/
theorem ok :
    finalOK (runWide bank 990 ⟨2282780808798057304827,2282782106856242246836,23588695654037,23588702988776,p0478,true⟩)
      2285082412058476159427 2285083710951113207823 23589805709289 23589813048124 = true := by decide +kernel

end Psi094.Range32.Chunks.C0478
