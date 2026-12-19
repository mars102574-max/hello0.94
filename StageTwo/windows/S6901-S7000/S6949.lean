import Joins.G70
import Direct300.Search

namespace Direct300.S6949
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24126584298 24129899439 80900978756 80912622706

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6949
