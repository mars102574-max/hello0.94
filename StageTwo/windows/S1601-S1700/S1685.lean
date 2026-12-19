import Joins.G17
import Direct300.Search

namespace Direct300.S1685
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6247135310 6250666948 19604381861 19616026870

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1685
