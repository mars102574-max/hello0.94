import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0447
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2011168768,2013265920]. -/
theorem ok :
    finalOK (runWide bank 959 ⟨2211300874500188141234,2211302146806882029860,23553715997821,23553723205584,p0447,true⟩)
      2213612256854486020076 2213613529988675236511 23554861917393 23554869129252 = true := by decide +kernel

end Psi094.Range32.Chunks.C0447
