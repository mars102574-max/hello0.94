import Joins.G07
import Direct300.Search

namespace Direct300.S0619
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2410230888 2413928463 7198299701 7209931671

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0619
