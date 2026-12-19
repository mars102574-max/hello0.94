import Joins.G17
import Direct300.Search

namespace Direct300.S1660
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6158812874 6162346940 19313256627 19324901636

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1660
