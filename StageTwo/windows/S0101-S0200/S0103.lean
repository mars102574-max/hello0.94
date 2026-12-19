import Joins.G02
import Direct300.Search

namespace Direct300.S0103
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 437530260 441688999 1187889870 1199845820

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0103
