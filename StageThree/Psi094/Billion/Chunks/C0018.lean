import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0018

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (138412032, 140509184]. -/
theorem ok :
    checkSieveChunk1e8 (trim 140509184 ps) 528 8
      152182485693018652265 152182831415818480238 20611164827847 20611168377881 p0018
      154488831965569971287 154489180016929573636 20627699146818 20627702700948 = true := by decide +kernel

end Psi094.Billion.Chunks.C0018
