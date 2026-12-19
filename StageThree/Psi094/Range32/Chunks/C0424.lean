import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0424
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1962934272,1965031424]. -/
theorem ok :
    finalOK (runWide bank 936 ⟨2158254473843775743008,2158255727099847542925,23527024740241,23527031853796,p0424,true⟩)
      2160561238477969112215 2160562492544103448560 23528198803143 23528205920794 = true := by decide +kernel

end Psi094.Range32.Chunks.C0424
