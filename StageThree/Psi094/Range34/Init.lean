import Psi094.Range34.Data
namespace Psi094.Range34.Init
open Psi094.Range34.Data Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

theorem seeds_ok : natListBeq smallOps ps = true := by decide +kernel
theorem powers_ok : ppListBeq (allPowers ps) book = true := by decide +kernel
theorem strict_ok : strictlyAfter start book = true := by decide +kernel
theorem book_ok : checkBook ps book = true := by rw [checkBook,seeds_ok,powers_ok,strict_ok];rfl

#print axioms book_ok
end Psi094.Range34.Init
