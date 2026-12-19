import Joins.G20
import Direct300.Search

namespace Direct300.S1904
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7018365887 7021877798 22154638928 22166283937

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1904
