import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0180
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1451229184,1453326336]. -/
theorem ok :
    finalOK (runWide bank 692 ⟨1595636617541764698891,1595637678622757950081,23194940225474,23194946339604,p0180,true⟩)
      1597936497703961485740 1597937559545498844107 23196527965712 23196534083938 = true := by decide +kernel

end Psi094.Range32.Chunks.C0180
