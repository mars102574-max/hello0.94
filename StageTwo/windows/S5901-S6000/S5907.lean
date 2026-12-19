import Joins.G60
import Direct300.Search

namespace Direct300.S5907
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20660330865 20663669468 68767983474 68779627424

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5907
