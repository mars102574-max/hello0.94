import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0502
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2126512128,2128609280]. -/
theorem ok :
    finalOK (runWide bank 1014 ⟨2338126774761316039131,2338128092984933256332,23615032472468,23615039905511,p0502,true⟩)
      2340434264327066029169 2340435583388188913161 23616116267090 23616123704229 = true := by decide +kernel

end Psi094.Range32.Chunks.C0502
