import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0022

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (146800640, 148897792]. -/
theorem ok :
    checkSieveChunk1e8 (trim 148897792 ps) 560 8
      161410968270496424043 161411323218428406908 20675860633592 20675864200010 p0022
      163717442500488157312 163717799664047480441 20691456802649 20691460373163 = true := by decide +kernel

end Psi094.Billion.Chunks.C0022
