import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0011

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (123731968, 125829120]. -/
theorem ok :
    checkSieveChunk1e8 (trim 125829120 ps) 472 8
      136041546350657978151 136041874573453263493 20487890569205 20487894090567 p0011
      138349808199413047849 138350139117560978707 20506370189195 20506373714653 = true := by decide +kernel

end Psi094.Billion.Chunks.C0011
