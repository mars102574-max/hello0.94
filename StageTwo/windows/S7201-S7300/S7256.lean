import Joins.G73
import Direct300.Search

namespace Direct300.S7256
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25143378260 25146687212 84475671224 84487315173

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7256
