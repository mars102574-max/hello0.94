import Joins.G01
import Direct300.Search

namespace Direct300.S0029
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 130435303 134792519 329005945 340701378

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0029
