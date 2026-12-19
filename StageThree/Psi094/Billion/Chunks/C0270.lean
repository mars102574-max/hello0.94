import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0270

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (666894336, 668991488]. -/
theorem ok :
    checkFast (trim 668991488 ps) 2544 8
      733264006282613524434 733264695587206482992 22340032701635 22340037283861 p0270
      735568100438287182854 735568790655035034596 22343484857895 22343489444217 = true := by decide +kernel

end Psi094.Billion.Chunks.C0270
