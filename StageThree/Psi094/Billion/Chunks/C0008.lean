import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0008

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (117440512, 119537664]. -/
theorem ok :
    checkSieveChunk1e8 (trim 119537664 ps) 448 8
      129127396291225579018 129127716700869602028 20430511732905 20430515241979 p0008
      131430191479445862182 131430514655485221030 20449972621701 20449976134871 = true := by decide +kernel

end Psi094.Billion.Chunks.C0008
