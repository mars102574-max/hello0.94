import Joins.G42
import Direct300.Search

namespace Direct300.S4194
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14900615166 14904004616 48821710519 48833355526

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4194
