import Joins.G80
import Direct300.Search

namespace Direct300.S7950
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27435210978 27438506927 92556572110 92568216060

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7950
