import Joins.G06
import Direct300.Search

namespace Direct300.S0585
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2284339136 2288046766 6802812733 6814444705

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0585
