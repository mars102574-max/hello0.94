import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0635
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2405433344,2407530496]. -/
theorem ok :
    finalOK (runWide bank 1147 ⟨2644792241890259947534,2644793675970093758909,23750543629645,23750551607456,p0635,true⟩)
      2647095152855435206864 2647096587816508578524 23751501807622 23751509789529 = true := by decide +kernel

end Psi094.Range32.Chunks.C0635
