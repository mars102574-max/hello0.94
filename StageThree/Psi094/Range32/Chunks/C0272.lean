import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0272
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1644167168,1646264320]. -/
theorem ok :
    finalOK (runWide bank 784 ⟨1807790830217865134746,1807791962211541577265,23332184459172,23332190950135,p0272,true⟩)
      1810094217657382559653 1810095350428029568959 23333586002134 23333592497193 = true := by decide +kernel

end Psi094.Range32.Chunks.C0272
