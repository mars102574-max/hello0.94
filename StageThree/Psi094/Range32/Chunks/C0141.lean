import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0141
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1369440256,1371537408]. -/
theorem ok :
    finalOK (runWide bank 653 ⟨1505720476578173969758,1505721508005134663410,23131158939850,23131164894236,p0141,true⟩)
      1508028992271759817299 1508030024457353192741 23132841434608 23132847393090 = true := by decide +kernel

end Psi094.Range32.Chunks.C0141
