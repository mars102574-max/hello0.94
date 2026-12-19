import Joins.G28
import Direct300.Search

namespace Direct300.S2758
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9990901411 9994354799 32099476977 32111121987

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2758
