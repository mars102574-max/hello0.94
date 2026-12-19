import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0741
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2627731456,2629828608]. -/
theorem ok :
    finalOK (runWide bank 1253 ⟨2889241765263458805787,2889243297234699879234,23847730151795,23847738563782,p0741,true⟩)
      2891543029993345971603 2891544562887062588379 23848607302895 23848615718978 = true := by decide +kernel

end Psi094.Range32.Chunks.C0741
