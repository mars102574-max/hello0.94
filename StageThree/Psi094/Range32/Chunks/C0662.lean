import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0662
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2462056448,2464153600]. -/
theorem ok :
    finalOK (runWide bank 1174 ⟨2707047641431465187856,2707049099949855175304,23776125779990,23776133868393,p0662,true⟩)
      2709346897452951838108 2709348356899965552236 23777061930816 23777070023315 = true := by decide +kernel

end Psi094.Range32.Chunks.C0662
