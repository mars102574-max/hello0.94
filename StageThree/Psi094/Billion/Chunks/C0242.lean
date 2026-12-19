import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0242

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (608174080, 610271232]. -/
theorem ok :
    checkFast (trim 610271232 ps) 2320 8
      668703494492913763379 668704157558723995462 22238690267155 22238694734693 p0242
      671006651385484582816 671007315387404758497 22242475162281 22242479633915 = true := by decide +kernel

end Psi094.Billion.Chunks.C0242
