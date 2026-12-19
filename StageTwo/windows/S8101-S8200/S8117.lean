import Joins.G82
import Direct300.Search

namespace Direct300.S8117
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27985389084 27988682088 94501111659 94512755610

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8117
