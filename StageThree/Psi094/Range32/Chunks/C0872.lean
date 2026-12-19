import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0872
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2902458368,2904555520]. -/
theorem ok :
    finalOK (runWide bank 1384 ⟨3191292686122795218446,3191294347203779675579,23957062194049,23957071142612,p0872,true⟩)
      3193601430427047912397 3193603092587578317206 23957856349713 23957865302372 = true := by decide +kernel

end Psi094.Range32.Chunks.C0872
