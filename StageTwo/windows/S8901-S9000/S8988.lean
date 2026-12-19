import Joins.G90
import Direct300.Search

namespace Direct300.S8988
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30847230272 30850508908 104642991594 104654635543

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8988
