import Joins.G93
import Direct300.Search

namespace Direct300.S9219
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31604184205 31607459283 107332743908 107344387854

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9219
