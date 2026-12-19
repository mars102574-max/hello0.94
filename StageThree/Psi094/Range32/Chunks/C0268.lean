import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0268
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1635778560,1637875712]. -/
theorem ok :
    finalOK (runWide bank 780 ⟨1798568694321346090305,1798569823200255950759,23326560353246,23326566827825,p0268,true⟩)
      1800879271559378014862 1800880401216896228691 23327969079024 23327975557699 = true := by decide +kernel

end Psi094.Range32.Chunks.C0268
