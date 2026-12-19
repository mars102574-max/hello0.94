import Joins.G02
import Direct300.Search

namespace Direct300.S0165
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 685808424 689762254 1911020014 1922668529

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0165
