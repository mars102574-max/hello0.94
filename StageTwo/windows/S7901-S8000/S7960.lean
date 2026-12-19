import Joins.G80
import Direct300.Search

namespace Direct300.S7960
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27468169666 27471465437 92673011602 92684655553

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7960
