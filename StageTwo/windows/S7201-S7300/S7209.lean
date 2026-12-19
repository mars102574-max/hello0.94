import Joins.G73
import Direct300.Search

namespace Direct300.S7209
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24987835247 24991145128 83928405601 83940049552

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7209
