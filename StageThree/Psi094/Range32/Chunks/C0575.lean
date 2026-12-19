import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0575
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2279604224,2281701376]. -/
theorem ok :
    finalOK (runWide bank 1087 ⟨2506465918161247501862,2506467299110106348287,23691468943813,23691476675864,p0575,true⟩)
      2508765863907305774148 2508767245702816551123 23692479986954 23692487723101 = true := by decide +kernel

end Psi094.Range32.Chunks.C0575
