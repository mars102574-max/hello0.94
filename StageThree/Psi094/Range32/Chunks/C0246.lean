import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0246
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1589641216,1591738368]. -/
theorem ok :
    finalOK (runWide bank 758 ⟨1747837024124602667703,1747838135938031944816,23295102774700,23295109159167,p0246,true⟩)
      1750143485760033917995 1750144598347753033422 23296552360138 23296558748701 = true := by decide +kernel

end Psi094.Range32.Chunks.C0246
