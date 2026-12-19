import Joins.G22
import Direct300.Search

namespace Direct300.S2200
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8054402032 8057890892 25601561718 25613206728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2200
