import Joins.G85
import Direct300.Search

namespace Direct300.S8432
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29021834605 29025122228 98168955723 98180599672

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8432
