import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0365

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (866123776, 868220928]. -/
theorem ok :
    checkFast (trim 868220928 ps) 3304 8
      952312763572852828813 952313552790495257940 22627440676491 22627445647837 p0365
      954621067664512654915 954621857987317083263 22630099711881 22630104687323 = true := by decide +kernel

end Psi094.Billion.Chunks.C0365
