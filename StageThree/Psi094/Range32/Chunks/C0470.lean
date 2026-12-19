import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0470
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2059403264,2061500416]. -/
theorem ok :
    finalOK (runWide bank 982 ⟨2264333859157094792666,2264335150545872639894,23579774634316,23579781936287,p0470,true⟩)
      2266637421948032358976 2266638714169219359186 23580893728213 23580901034280 = true := by decide +kernel

end Psi094.Range32.Chunks.C0470
