import Joins.G64
import Direct300.Search

namespace Direct300.S6312
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22010499253 22013828240 73483782981 73495426932

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6312
