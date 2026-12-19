import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0047
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1172307968,1174405120]. -/
theorem ok :
    finalOK (runWide bank 559 ⟨1288971778291513453821,1288972738813446834268,22960264623382,22960270192744,p0047,true⟩)
      1291277776225971251501 1291278737500167311066 22962229790273 22962235363731 = true := by decide +kernel

end Psi094.Range32.Chunks.C0047
