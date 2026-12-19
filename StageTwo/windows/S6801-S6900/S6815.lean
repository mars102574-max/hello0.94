import Joins.G69
import Direct300.Search

namespace Direct300.S6815
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23682167389 23685485325 79340689534 79352333483

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6815
