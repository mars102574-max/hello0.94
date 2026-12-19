import Psi094.EM.G14724.Spec
import Psi094.EM.G8192.Core

namespace Generated.Psi094.EM.G14724.Core
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel Generated.Psi094.EM.G14724
def core : BluesteinCore := Generated.Psi094.EM.G8192.Core.core
theorem core_ok : checkBluesteinCore alpha96 cert.K cert.M cert.cIdx core = true :=
  Generated.Psi094.EM.G8192.Core.core_ok
end Generated.Psi094.EM.G14724.Core
