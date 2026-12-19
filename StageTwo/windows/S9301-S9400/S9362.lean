import Joins.G94
import Direct300.Search

namespace Direct300.S9362
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32072367021 32075639945 108997828672 109009472622

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9362
