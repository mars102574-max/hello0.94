import Joins.G71
import Direct300.Search

namespace Direct300.S7061
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24497752541 24501065390 82205101090 82216745038

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7061
