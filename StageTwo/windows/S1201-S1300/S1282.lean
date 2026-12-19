import Joins.G13
import Direct300.Search

namespace Direct300.S1282
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4815259272 4818835837 14911443062 14923088073

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1282
