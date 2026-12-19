import Joins.G91
import Direct300.Search

namespace Direct300.S9096
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31201233145 31204510106 105900538127 105912182078

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9096
