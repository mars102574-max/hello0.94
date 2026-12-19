import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk19
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 87620551171826344615
def psiHiIn  : Nat := 87620818605595235960
def lgLoIn   : Nat := 20004159063829
def lgHiIn   : Nat := 20004162490983
def psiLoOut : Nat := 92234685252389503936
def psiHiOut : Nat := 92234959819103485408
def lgLoOut  : Nat := 20060556633322
def lgHiOut  : Nat := 20060560068668

/-- Pure-kernel verification of segment range `[304, 320)` covering `(79691776, 83886080]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_19 304 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_19
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk19
