import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0411

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (962592768, 964689920]. -/
theorem ok :
    checkFast (trim 964689920 ps) 3672 8
      1058382043160760662775 1058382888957898615520 22743551895057 22743557054819 p0411
      1060689804570403686698 1060690651656517979737 22745944737523 22745949901381 = true := by decide +kernel

end Psi094.Billion.Chunks.C0411
