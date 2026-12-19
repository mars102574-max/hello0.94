import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0181
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1453326336,1455423488]. -/
theorem ok :
    finalOK (runWide bank 693 ⟨1597936497703961485740,1597937559545498844107,23196527965712,23196534083938,p0181,true⟩)
      1600246289733155286288 1600247352338459577972 23198113416477 23198119538799 = true := by decide +kernel

end Psi094.Range32.Chunks.C0181
