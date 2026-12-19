import Joins.G23
import Direct300.Search

namespace Direct300.S2264
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8277545310 8281029630 26346842321 26358487329

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2264
