import Joins.G08
import Direct300.Search

namespace Direct300.S0724
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2796999125 2800669088 8419656513 8431288481

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0724
