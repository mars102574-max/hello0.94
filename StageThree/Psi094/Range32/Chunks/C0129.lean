import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0129
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1344274432,1346371584]. -/
theorem ok :
    finalOK (runWide bank 641 ⟨1478047019334378164775,1478048041675230812556,23110765586055,23110771491289,p0129,true⟩)
      1480345146570689645374 1480346169665582946407 23112479553928 23112485463258 = true := by decide +kernel

end Psi094.Range32.Chunks.C0129
