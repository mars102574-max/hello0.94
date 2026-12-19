import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0055

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (216006656, 218103808]. -/
theorem ok :
    checkSieveChunk1e8 (trim 218103808 ps) 824 8
      237500287762132109680 237500715149732927344 21100529061029 21100532762615 p0055
      239804239823530475499 239804669978786780711 21111152442372 21111156148054 = true := by decide +kernel

end Psi094.Billion.Chunks.C0055
