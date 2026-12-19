import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0320
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1744830464,1746927616]. -/
theorem ok :
    finalOK (runWide bank 832 ⟨1918462467163214338032,1918463636805169086776,23397521117538,23397527805109,p0320,true⟩)
      1920770920019461129561 1920772090450226013166 23398841850599 23398848542266 = true := by decide +kernel

end Psi094.Range32.Chunks.C0320
