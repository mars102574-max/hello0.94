import Joins.G03
import Direct300.Search

namespace Direct300.S0246
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1002865243 1006743640 2855160755 2866821022

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0246
