import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk07
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 32281936377175902368
def psiHiIn  : Nat := 32282120093234719303
def lgLoIn   : Nat := 18906265090590
def lgHiIn   : Nat := 18906268345712
def psiLoOut : Nat := 36895648311952732429
def psiHiOut : Nat := 36895841533851296780
def lgLoOut  : Nat := 19053084401228
def lgHiOut  : Nat := 19053087672734

/-- Pure-kernel verification of segment range `[112, 128)` covering `(29360128, 33554432]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_07 112 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_07
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk07
