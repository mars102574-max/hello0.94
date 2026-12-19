import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0873
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2904555520,2906652672]. -/
theorem ok :
    finalOK (runWide bank 1385 ⟨3193601430427047912397,3193603092587578317206,23957856349713,23957865302372,p0873,true⟩)
      3195906078501831594865 3195907741699937704470 23958649932187 23958658888942 = true := by decide +kernel

end Psi094.Range32.Chunks.C0873
