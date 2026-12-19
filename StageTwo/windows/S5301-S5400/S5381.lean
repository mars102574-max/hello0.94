import Joins.G54
import Direct300.Search

namespace Direct300.S5381
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18900698340 18904050559 62643266086 62654910035

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5381
