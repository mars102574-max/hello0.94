import Joins.G13
import Direct300.Search

namespace Direct300.S1281
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4811682577 4815259272 14899798052 14911443062

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1281
