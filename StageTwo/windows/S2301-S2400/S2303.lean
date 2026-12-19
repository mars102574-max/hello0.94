import Joins.G24
import Direct300.Search

namespace Direct300.S2303
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8413382379 8416864001 26800997688 26812642697

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2303
