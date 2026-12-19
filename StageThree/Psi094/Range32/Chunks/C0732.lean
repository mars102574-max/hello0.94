import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0732
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2608857088,2610954240]. -/
theorem ok :
    finalOK (runWide bank 1244 ⟨2868488981369257213205,2868490504847680574256,23839804142500,23839812517623,p0732,true⟩)
      2870794166260753152865 2870795690632616147871 23840687637020 23840696016239 = true := by decide +kernel

end Psi094.Range32.Chunks.C0732
