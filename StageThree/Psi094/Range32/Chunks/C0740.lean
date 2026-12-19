import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0740
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2625634304,2627731456]. -/
theorem ok :
    finalOK (runWide bank 1252 ⟨2886936376109333908610,2886937907129069107478,23846852300374,23846860708265,p0740,true⟩)
      2889241765263458805787 2889243297234699879234 23847730151795 23847738563782 = true := by decide +kernel

end Psi094.Range32.Chunks.C0740
