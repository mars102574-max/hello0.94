import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0574
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2277507072,2279604224]. -/
theorem ok :
    finalOK (runWide bank 1086 ⟨2504167148582210498628,2504168528649193243041,23690456970129,23690464698084,p0574,true⟩)
      2506465918161247501862 2506467299110106348287 23691468943813 23691476675864 = true := by decide +kernel

end Psi094.Range32.Chunks.C0574
