import Joins.G51
import Direct300.Search

namespace Direct300.S5005
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17638282668 17641645538 58265141109 58276785061

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5005
