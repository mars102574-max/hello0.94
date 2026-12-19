import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0030

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (163577856, 165675008]. -/
theorem ok :
    checkSieveChunk1e8 (trim 165675008 ps) 624 8
      179854737227854043584 179855109878938013526 20794842711832 20794846311018 p0030
      182156031329594127986 182156406116425924029 20808849416717 20808853019999 = true := by decide +kernel

end Psi094.Billion.Chunks.C0030
