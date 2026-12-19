import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0364

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (864026624, 866123776]. -/
theorem ok :
    checkFast (trim 866123776 ps) 3296 8
      950005583721499167952 950006371466154010380 22624775194925 22624780162175 p0364
      952312763572852828813 952313552790495257940 22627440676491 22627445647837 = true := by decide +kernel

end Psi094.Billion.Chunks.C0364
