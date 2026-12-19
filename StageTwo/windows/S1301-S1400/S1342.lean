import Joins.G14
import Direct300.Search

namespace Direct300.S1342
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5029627187 5033196156 15610143628 15621788637

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1342
