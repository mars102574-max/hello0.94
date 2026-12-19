import Joins.G43
import Direct300.Search

namespace Direct300.S4256
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15110693939 15114081193 49543701104 49555346111

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4256
