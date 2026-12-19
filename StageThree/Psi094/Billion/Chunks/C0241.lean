import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0241

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (606076928, 608174080]. -/
theorem ok :
    checkFast (trim 608174080 ps) 2312 8
      666395899345290380641 666396561508987548149 22234892298027 22234896761469 p0241
      668703494492913763379 668704157558723995462 22238690267155 22238694734693 = true := by decide +kernel

end Psi094.Billion.Chunks.C0241
