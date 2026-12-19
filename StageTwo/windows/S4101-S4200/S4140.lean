import Joins.G42
import Direct300.Search

namespace Direct300.S4140
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14717531539 14720922932 48192880007 48204525017

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4140
