import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0019

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (140509184, 142606336]. -/
theorem ok :
    checkSieveChunk1e8 (trim 142606336 ps) 536 8
      154488831965569971287 154489180016929573636 20627699146818 20627702700948 p0019
      156795428215823712803 156795778637885665578 20643988503856 20643992062082 = true := by decide +kernel

end Psi094.Billion.Chunks.C0019
