import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0830
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2814377984,2816475136]. -/
theorem ok :
    finalOK (runWide bank 1342 ⟨3094436682552839495669,3094438301267711329900,23923178838961,23923187615492,p0830,true⟩)
      3096745643612554270785 3096747263332712696872 23923997839811 23924006620438 = true := by decide +kernel

end Psi094.Range32.Chunks.C0830
