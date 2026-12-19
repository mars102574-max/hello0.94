import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0805
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2761949184,2764046336]. -/
theorem ok :
    finalOK (runWide bank 1317 ⟨3036783498863361354320,3036785092861764884005,23902503001692,23902511675823,p0805,true⟩)
      3039091624484612790886 3039093219509386833597 23903337543411 23903346221638 = true := by decide +kernel

end Psi094.Range32.Chunks.C0805
