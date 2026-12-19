import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0023

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (148897792, 150994944]. -/
theorem ok :
    checkSieveChunk1e8 (trim 150994944 ps) 568 8
      163717442500488157312 163717799664047480441 20691456802649 20691460373163 p0023
      166018991519159832752 166019350931205840782 20706834836310 20706838410920 = true := by decide +kernel

end Psi094.Billion.Chunks.C0023
