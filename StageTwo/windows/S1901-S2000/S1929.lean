import Joins.G20
import Direct300.Search

namespace Direct300.S1929
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7106138485 7109648303 22445764160 22457409170

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1929
