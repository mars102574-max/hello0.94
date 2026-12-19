import Joins.G77
import Direct300.Search

namespace Direct300.S7664
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26491827766 26495128919 89226402580 89238046530

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7664
