import Joins.G68
import Direct300.Search

namespace Direct300.S6710
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23333666127 23336986295 78118074846 78129718794

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6710
