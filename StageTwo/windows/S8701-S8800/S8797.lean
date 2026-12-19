import Joins.G88
import Direct300.Search

namespace Direct300.S8797
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30220722193 30224003847 102418997255 102430641206

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8797
