import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0151
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1390411776,1392508928]. -/
theorem ok :
    finalOK (runWide bank 663 ⟨1528770235197089213782,1528771274221546066095,23147869141197,23147875136543,p0151,true⟩)
      1531081574782339919264 1531082614567497685084 23149526277994 23149532277436 = true := by decide +kernel

end Psi094.Range32.Chunks.C0151
