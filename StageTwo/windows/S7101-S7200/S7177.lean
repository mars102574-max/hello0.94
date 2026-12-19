import Joins.G72
import Direct300.Search

namespace Direct300.S7177
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24881908568 24885219085 83555799219 83567443168

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7177
