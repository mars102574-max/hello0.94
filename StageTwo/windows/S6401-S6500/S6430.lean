import Joins.G65
import Direct300.Search

namespace Direct300.S6430
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22403162626 22406488937 74857769012 74869412962

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6430
