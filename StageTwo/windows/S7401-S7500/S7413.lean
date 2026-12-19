import Joins.G75
import Direct300.Search

namespace Direct300.S7413
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25662644411 25665950307 86303771280 86315415230

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7413
