import Joins.G18
import Direct300.Search

namespace Direct300.S1760
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6511745024 6515269607 20477757568 20489402578

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1760
