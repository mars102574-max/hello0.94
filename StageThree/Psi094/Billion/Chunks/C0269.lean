import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0269

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (664797184, 666894336]. -/
theorem ok :
    checkFast (trim 666894336 ps) 2536 8
      730959185152114698842 730959873515116043537 22336569672379 22336574250509 p0269
      733264006282613524434 733264695587206482992 22340032701635 22340037283861 = true := by decide +kernel

end Psi094.Billion.Chunks.C0269
