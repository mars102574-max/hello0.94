import Joins.G02
import Direct300.Search

namespace Direct300.S0102
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 433369332 437530260 1175933921 1187889870

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0102
