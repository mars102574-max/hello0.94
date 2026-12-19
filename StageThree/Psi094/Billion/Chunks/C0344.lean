import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0344

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (822083584, 824180736]. -/
theorem ok :
    checkFast (trim 824180736 ps) 3136 8
      903893685431332164875 903894450312380751070 22570061882701 22570066768031 p0344
      906202200287877694768 906202966342001050718 22572863185579 22572868075005 = true := by decide +kernel

end Psi094.Billion.Chunks.C0344
