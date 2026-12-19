import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0282
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1665138688,1667235840]. -/
theorem ok :
    finalOK (runWide bank 794 ⟨1830833060102893462246,1830834199887525091143,23346120137303,23346126669226,p0282,true⟩)
      1833143693959585533642 1833144834528634070275 23347504039651 23347510575670 = true := by decide +kernel

end Psi094.Range32.Chunks.C0282
