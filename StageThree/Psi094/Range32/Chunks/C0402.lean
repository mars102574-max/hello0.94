import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0402
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1916796928,1918894080]. -/
theorem ok :
    finalOK (runWide bank 914 ⟨2107531912585068495948,2107533147883307993739,23500873003139,23500880026582,p0402,true⟩)
      2109834152296755280099 2109835388415819049738 23502075310390 23502082337929 = true := by decide +kernel

end Psi094.Range32.Chunks.C0402
