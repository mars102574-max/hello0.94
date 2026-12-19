import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0006

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (113246208, 115343360]. -/
theorem ok :
    checkSieveChunk1e8 (trim 115343360 ps) 432 8
      124520460136619678307 124520775118985595391 20390525089345 20390528590227 p0006
      126820856406857369767 126821174034564238092 20410700178637 20410703683615 = true := by decide +kernel

end Psi094.Billion.Chunks.C0006
