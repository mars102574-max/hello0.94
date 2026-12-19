import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0241
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1579155456,1581252608]. -/
theorem ok :
    finalOK (runWide bank 753 ⟨1736305197724017242843,1736306305669070097498,23287826041295,23287832405282,p0241,true⟩)
      1738613466154515415095 1738614574872913751251 23289285245772 23289291613855 = true := by decide +kernel

end Psi094.Range32.Chunks.C0241
