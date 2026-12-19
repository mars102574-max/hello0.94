import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0606
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2344615936,2346713088]. -/
theorem ok :
    finalOK (runWide bank 1118 ⟨2577936368458314812095,2577937776612858602690,23722386888470,23722394747497,p0606,true⟩)
      2580242054314890697079 2580243463341142566919 23723369909767 23723377772890 = true := by decide +kernel

end Psi094.Range32.Chunks.C0606
