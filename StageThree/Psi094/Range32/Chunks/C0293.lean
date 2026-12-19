import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0293
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1688207360,1690304512]. -/
theorem ok :
    finalOK (runWide bank 805 ⟨1856204913527410106947,1856206061922880851860,23361248096758,23361254673737,p0293,true⟩)
      1858513200605669605615 1858514349784045539294 23362613100321 23362619681396 = true := by decide +kernel

end Psi094.Range32.Chunks.C0293
