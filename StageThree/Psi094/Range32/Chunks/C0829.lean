import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0829
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2812280832,2814377984]. -/
theorem ok :
    finalOK (runWide bank 1341 ⟨3092132644834427506720,3092134262586811914982,23922359227596,23922368000031,p0829,true⟩)
      3094436682552839495669 3094438301267711329900 23923178838961 23923187615492 = true := by decide +kernel

end Psi094.Range32.Chunks.C0829
