import Joins.G71
import Direct300.Search

namespace Direct300.S7050
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24461309857 24464622930 82077017644 82088661594

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7050
