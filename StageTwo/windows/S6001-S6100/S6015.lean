import Joins.G61
import Direct300.Search

namespace Direct300.S6015
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21020758664 21024094634 70025530011 70037173959

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6015
