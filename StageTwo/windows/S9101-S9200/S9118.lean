import Joins.G92
import Direct300.Search

namespace Direct300.S9118
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31273322722 31276599344 106156705018 106168348967

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9118
