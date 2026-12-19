import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0017

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (136314880, 138412032]. -/
theorem ok :
    checkSieveChunk1e8 (trim 138412032 ps) 520 8
      149876304756098984484 149876648163009315297 20594378066743 20594381612681 p0017
      152182485693018652265 152182831415818480238 20611164827847 20611168377881 = true := by decide +kernel

end Psi094.Billion.Chunks.C0017
