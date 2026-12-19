import Joins.G76
import Direct300.Search

namespace Direct300.S7530
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26049304373 26052608036 87666113361 87677757309

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7530
