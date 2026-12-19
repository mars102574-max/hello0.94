import Joins.G71
import Direct300.Search

namespace Direct300.S7051
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24464622930 24467935982 82088661594 82100305542

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7051
