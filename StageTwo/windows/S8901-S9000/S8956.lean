import Joins.G90
import Direct300.Search

namespace Direct300.S8956
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30742305656 30745584793 104270385211 104282029160

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8956
