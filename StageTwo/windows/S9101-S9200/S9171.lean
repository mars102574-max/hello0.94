import Joins.G92
import Direct300.Search

namespace Direct300.S9171
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31446962543 31450238352 106773834335 106785478283

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9171
