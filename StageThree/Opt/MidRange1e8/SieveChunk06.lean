import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk06
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 27670039002556459245
def psiHiIn  : Nat := 27670211784740929255
def lgLoIn   : Nat := 18736774633966
def lgHiIn   : Nat := 18736777872704
def psiLoOut : Nat := 32281936377175902368
def psiHiOut : Nat := 32282120093234719303
def lgLoOut  : Nat := 18906265090590
def lgHiOut  : Nat := 18906268345712

/-- Pure-kernel verification of segment range `[96, 112)` covering `(25165824, 29360128]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_06 96 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_06
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk06
