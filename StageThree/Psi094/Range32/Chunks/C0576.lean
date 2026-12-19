import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0576
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2281701376,2283798528]. -/
theorem ok :
    finalOK (runWide bank 1088 ⟨2508765863907305774148,2508767245702816551123,23692479986954,23692487723101,p0576,true⟩)
      2511069793381614250055 2511071176049712904639 23693490101249 23693497841492 = true := by decide +kernel

end Psi094.Range32.Chunks.C0576
