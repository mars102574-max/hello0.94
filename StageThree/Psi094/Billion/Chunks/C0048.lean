import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0048

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (201326592, 203423744]. -/
theorem ok :
    checkSieveChunk1e8 (trim 203423744 ps) 768 8
      221358590122912315124 221359001698381480389 21023144570891 21023148243805 p0048
      223664999025336920373 223665412710468351022 21034538573726 21034542250736 = true := by decide +kernel

end Psi094.Billion.Chunks.C0048
