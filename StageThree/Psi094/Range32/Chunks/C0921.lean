import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0921
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3005218816,3007315968]. -/
theorem ok :
    finalOK (runWide bank 1433 ⟨3304266377730596281687,3304268089746585934585,23995316611100,23995325760367,p0921,true⟩)
      3306565549634533964954 3306567262712112486572 23996083620782 23996092774145 = true := by decide +kernel

end Psi094.Range32.Chunks.C0921
