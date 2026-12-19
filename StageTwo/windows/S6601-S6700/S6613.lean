import Joins.G67
import Direct300.Search

namespace Direct300.S6613
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23011507378 23014829642 76988611755 77000255703

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6613
