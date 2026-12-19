import Joins.G02
import Direct300.Search

namespace Direct300.S0183
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 756796429 760729392 2120693259 2132341773

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0183
