import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0054

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (213909504, 216006656]. -/
theorem ok :
    checkSieveChunk1e8 (trim 216006656 ps) 816 8
      235191075003712770056 235191499985316332054 21089802035263 21089805732753 p0054
      237500287762132109680 237500715149732927344 21100529061029 21100532762615 = true := by decide +kernel

end Psi094.Billion.Chunks.C0054
