import Joins.G20
import Direct300.Search

namespace Direct300.S1942
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7151759649 7155268390 22597149284 22608794293

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1942
