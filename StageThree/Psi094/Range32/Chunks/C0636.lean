import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0636
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2407530496,2409627648]. -/
theorem ok :
    finalOK (runWide bank 1148 ⟨2647095152855435206864,2647096587816508578524,23751501807622,23751509789529,p0636,true⟩)
      2649403061404473259843 2649404497265874942234 23752459151309 23752467137312 = true := by decide +kernel

end Psi094.Range32.Chunks.C0636
