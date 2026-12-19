import Joins.G85
import Direct300.Search

namespace Direct300.S8460
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29113881723 29117168878 98494986308 98506630257

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8460
