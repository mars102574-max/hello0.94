import Joins.G60
import Direct300.Search

namespace Direct300.S5939
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20767153970 20770491788 69140589854 69152233805

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5939
