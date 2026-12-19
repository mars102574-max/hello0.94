import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0268

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (662700032, 664797184]. -/
theorem ok :
    checkFast (trim 664797184 ps) 2528 8
      728655258014946661699 728655945438045935024 22333095701415 22333100275449 p0268
      730959185152114698842 730959873515116043537 22336569672379 22336574250509 = true := by decide +kernel

end Psi094.Billion.Chunks.C0268
