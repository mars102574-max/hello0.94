import Joins.G90
import Direct300.Search

namespace Direct300.S8919
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30620966554 30624246272 103839559084 103851203034

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8919
