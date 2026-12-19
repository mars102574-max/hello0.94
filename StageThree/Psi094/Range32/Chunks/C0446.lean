import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0446
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2009071616,2011168768]. -/
theorem ok :
    finalOK (runWide bank 958 ⟨2208997754144169497470,2208999025626597045426,23552568882713,23552576086380,p0446,true⟩)
      2211300874500188141234 2211302146806882029860 23553715997821 23553723205584 = true := by decide +kernel

end Psi094.Range32.Chunks.C0446
