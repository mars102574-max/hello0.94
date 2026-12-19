import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0325

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (782237696, 784334848]. -/
theorem ok :
    checkFast (trim 784334848 ps) 2984 8
      860066937165367477255 860067681421276000896 22515434421830 22515439229336 p0325
      862376214456877026422 862376959708767028643 22518378228022 22518383039624 = true := by decide +kernel

end Psi094.Billion.Chunks.C0325
