import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0834
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2822766592,2824863744]. -/
theorem ok :
    finalOK (runWide bank 1346 ⟨3103671900375975840490,3103673523197026967868,23926451188360,23926459981275,p0834,true⟩)
      3105978951990384343915 3105980575818593614298 23927267756226 23927276553237 = true := by decide +kernel

end Psi094.Range32.Chunks.C0834
