import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk08
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 36895648311952732429
def psiHiIn  : Nat := 36895841533851296780
def lgLoIn   : Nat := 19053084401228
def lgHiIn   : Nat := 19053087672734
def psiLoOut : Nat := 41503092259119438415
def psiHiOut : Nat := 41503293890245768346
def lgLoOut  : Nat := 19182588210276
def lgHiOut  : Nat := 19182591498166

/-- Pure-kernel verification of segment range `[128, 144)` covering `(33554432, 37748736]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_08 128 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_08
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk08
