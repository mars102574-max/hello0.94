import Joins.G76
import Direct300.Search

namespace Direct300.S7576
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26201253354 26204556150 88201735031 88213378980

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7576
