import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0882
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2923429888,2925527040]. -/
theorem ok :
    finalOK (runWide bank 1394 ⟨3214352300481896621152,3214353971865205414779,23964978055875,23964987045398,p0882,true⟩)
      3216657421823099260969 3216659094194536659013 23965766516607 23965775510226 = true := by decide +kernel

end Psi094.Range32.Chunks.C0882
