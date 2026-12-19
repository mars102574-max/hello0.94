import Joins.G18
import Direct300.Search

namespace Direct300.S1787
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6606876684 6610398807 20792172823 20803817834

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1787
