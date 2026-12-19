import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk13
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 59949383714011588414
def psiHiIn  : Nat := 59949611986475459899
def lgLoIn   : Nat := 19586905848990
def lgHiIn   : Nat := 19586909202416
def psiLoOut : Nat := 64563338813484888416
def psiHiOut : Nat := 64563572552302918521
def lgLoOut  : Nat := 19668388417920
def lgHiOut  : Nat := 19668391787730

/-- Pure-kernel verification of segment range `[208, 224)` covering `(54525952, 58720256]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_13 208 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_13
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk13
