import Joins.G63
import Direct300.Search

namespace Direct300.S6222
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21710796132 21714127197 72435827535 72447471486

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6222
