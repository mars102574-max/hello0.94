import Joins.G03
import Direct300.Search

namespace Direct300.S0241
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 983461274 987343678 2796859423 2808519689

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0241
