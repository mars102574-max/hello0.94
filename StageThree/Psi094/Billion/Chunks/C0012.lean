import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0012

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (125829120, 127926272]. -/
theorem ok :
    checkSieveChunk1e8 (trim 127926272 ps) 480 8
      138349808199413047849 138350139117560978707 20506370189195 20506373714653 p0012
      140655353009346403448 140655686605630818460 20524544346820 20524547876374 = true := by decide +kernel

end Psi094.Billion.Chunks.C0012
