import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0015

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (132120576, 134217728]. -/
theorem ok :
    checkSieveChunk1e8 (trim 134217728 ps) 504 8
      145268848665800651194 145269187410992555961 20560015535852 20560019073598 p0015
      147572017130787463729 147572358218937850065 20577331035400 20577334577242 = true := by decide +kernel

end Psi094.Billion.Chunks.C0015
