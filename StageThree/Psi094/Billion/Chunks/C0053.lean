import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0053

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (211812352, 213909504]. -/
theorem ok :
    checkSieveChunk1e8 (trim 213909504 ps) 808 8
      232889229578251651701 232889652391296384429 21078969322817 21078973016211 p0053
      235191075003712770056 235191499985316332054 21089802035263 21089805732753 = true := by decide +kernel

end Psi094.Billion.Chunks.C0053
