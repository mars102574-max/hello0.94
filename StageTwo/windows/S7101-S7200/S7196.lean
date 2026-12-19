import Joins.G72
import Direct300.Search

namespace Direct300.S7196
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24944804989 24948115128 83777034259 83788678208

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7196
