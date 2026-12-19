import Psi094.Billion.Data

namespace Psi094.Billion.Init

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

theorem book_ok : checkBook ps book = true := by decide +kernel

#print axioms book_ok
end Psi094.Billion.Init
