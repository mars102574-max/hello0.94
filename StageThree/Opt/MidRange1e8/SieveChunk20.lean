import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk20
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 92234685252389503936
def psiHiIn  : Nat := 92234959819103485408
def lgLoIn   : Nat := 20060556633322
def lgHiIn   : Nat := 20060560068668
def psiLoOut : Nat := 96844487964316856025
def psiHiOut : Nat := 96844769331158646862
def lgLoOut  : Nat := 20114201982028
def lgHiOut  : Nat := 20114205425566

/-- Pure-kernel verification of segment range `[320, 336)` covering `(83886080, 88080384]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_20 320 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_20
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk20
