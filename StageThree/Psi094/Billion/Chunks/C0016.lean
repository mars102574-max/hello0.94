import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0016

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (134217728, 136314880]. -/
theorem ok :
    checkSieveChunk1e8 (trim 136314880 ps) 512 8
      147572017130787463729 147572358218937850065 20577331035400 20577334577242 p0016
      149876304756098984484 149876648163009315297 20594378066743 20594381612681 = true := by decide +kernel

end Psi094.Billion.Chunks.C0016
