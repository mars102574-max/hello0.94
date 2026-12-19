import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0007

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (115343360, 117440512]. -/
theorem ok :
    checkSieveChunk1e8 (trim 117440512 ps) 440 8
      126820856406857369767 126821174034564238092 20410700178637 20410703683615 p0007
      129127396291225579018 129127716700869602028 20430511732905 20430515241979 = true := by decide +kernel

end Psi094.Billion.Chunks.C0007
