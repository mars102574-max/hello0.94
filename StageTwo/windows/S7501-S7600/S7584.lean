import Joins.G76
import Direct300.Search

namespace Direct300.S7584
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26227675197 26230977843 88294886628 88306530577

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7584
