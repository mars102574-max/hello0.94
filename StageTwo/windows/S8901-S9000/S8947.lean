import Joins.G90
import Direct300.Search

namespace Direct300.S8947
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30712792719 30716071997 104165589670 104177233618

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8947
