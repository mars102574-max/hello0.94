import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0791
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2732589056,2734686208]. -/
theorem ok :
    finalOK (runWide bank 1303 ⟨3004518484657219802330,3004520064981721167123,23890752415359,23890761032146,p0791,true⟩)
      3006822716711723990182 3006824298016181417930 23891595920351 23891604541234 = true := by decide +kernel

end Psi094.Range32.Chunks.C0791
