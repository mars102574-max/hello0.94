import Joins.G06
import Direct300.Search

namespace Direct300.S0509
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2001621066 2005353690 5918783045 5930415014

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0509
