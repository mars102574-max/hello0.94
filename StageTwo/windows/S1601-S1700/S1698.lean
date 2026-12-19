import Joins.G17
import Direct300.Search

namespace Direct300.S1698
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6293039111 6296569502 19755766983 19767411993

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1698
