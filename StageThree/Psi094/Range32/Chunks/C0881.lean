import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0881
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2921332736,2923429888]. -/
theorem ok :
    finalOK (runWide bank 1393 ⟨3212044594984099468303,3212046265378758829231,23964189029330,23964198014757,p0881,true⟩)
      3214352300481896621152 3214353971865205414779 23964978055875 23964987045398 = true := by decide +kernel

end Psi094.Range32.Chunks.C0881
