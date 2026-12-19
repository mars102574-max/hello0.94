import Joins.G08
import Direct300.Search

namespace Direct300.S0789
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3035059705 3038714686 9175734539 9187366506

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0789
