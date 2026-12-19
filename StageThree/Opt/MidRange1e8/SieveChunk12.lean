import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk12
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 55341003015551572548
def psiHiIn  : Nat := 55341225432705050722
def lgLoIn   : Nat := 19498897969396
def lgHiIn   : Nat := 19498901306438
def psiLoOut : Nat := 59949383714011588414
def psiHiOut : Nat := 59949611986475459899
def lgLoOut  : Nat := 19586905848990
def lgHiOut  : Nat := 19586909202416

/-- Pure-kernel verification of segment range `[192, 208)` covering `(50331648, 54525952]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_12 192 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_12
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk12
