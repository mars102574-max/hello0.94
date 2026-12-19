import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0324
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1753219072,1755316224]. -/
theorem ok :
    finalOK (runWide bank 836 ⟨1927685546499115599191,1927686719300434429147,23402794557552,23402801261507,p0324,true⟩)
      1929993747053891354452 1929994920648130708353 23404108975091 23404115683142 = true := by decide +kernel

end Psi094.Range32.Chunks.C0324
