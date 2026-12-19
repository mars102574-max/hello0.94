import Joins.G02
import Direct300.Search

namespace Direct300.S0161
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 669980703 673939511 1864425961 1876074475

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0161
