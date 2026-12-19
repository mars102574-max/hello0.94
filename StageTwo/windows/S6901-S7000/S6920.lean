import Joins.G70
import Direct300.Search

namespace Direct300.S6920
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24030436214 24033751955 80563304221 80574948170

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6920
