import Joins.G70
import Direct300.Search

namespace Direct300.S6948
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24123269136 24126584298 80889334806 80900978756

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6948
