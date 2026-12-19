import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0047

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (199229440, 201326592]. -/
theorem ok :
    checkSieveChunk1e8 (trim 201326592 ps) 760 8
      219050292702381345924 219050702175611857173 21011631256968 21011634925786 p0047
      221358590122912315124 221359001698381480389 21023144570891 21023148243805 = true := by decide +kernel

end Psi094.Billion.Chunks.C0047
