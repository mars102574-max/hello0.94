import Joins.G64
import Direct300.Search

namespace Direct300.S6350
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22136984686 22140312805 73926253062 73937897011

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6350
