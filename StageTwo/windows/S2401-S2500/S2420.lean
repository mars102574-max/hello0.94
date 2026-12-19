import Joins.G25
import Direct300.Search

namespace Direct300.S2420
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8820275374 8823749191 28163463793 28175108802

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2420
