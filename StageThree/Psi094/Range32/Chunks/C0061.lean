import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0061
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1201668096,1203765248]. -/
theorem ok :
    finalOK (runWide bank 573 ⟨1321243415942475444542,1321244386992890587930,22987462384086,22987468010792,p0061,true⟩)
      1323543671842788010445 1323544643643763257267 22989379578135 22989385208937 = true := by decide +kernel

end Psi094.Range32.Chunks.C0061
