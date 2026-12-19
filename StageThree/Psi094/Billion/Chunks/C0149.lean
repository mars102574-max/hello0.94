import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0149

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (413138944, 415236096]. -/
theorem ok :
    checkFast (trim 415236096 ps) 1576 8
      454251698276894434466 454252272856140025970 21813534386470 21813538473080 p0149
      456559210295391400852 456559785889630749915 21819101543729 21819105634435 = true := by decide +kernel

end Psi094.Billion.Chunks.C0149
