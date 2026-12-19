import Joins.G12
import Direct300.Search

namespace Direct300.S1140
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4306229975 4309822145 13258555874 13270187844

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1140
