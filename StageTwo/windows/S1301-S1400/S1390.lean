import Joins.G14
import Direct300.Search

namespace Direct300.S1390
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5200800167 5204363321 16169104081 16180749090

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1390
