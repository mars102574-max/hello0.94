import Joins.G77
import Direct300.Search

namespace Direct300.S7677
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26534741303 26538042214 89377773923 89389417871

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7677
