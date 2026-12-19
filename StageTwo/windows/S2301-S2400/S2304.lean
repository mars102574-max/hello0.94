import Joins.G24
import Direct300.Search

namespace Direct300.S2304
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8416864001 8420345555 26812642697 26824287707

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2304
