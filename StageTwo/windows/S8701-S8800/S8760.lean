import Joins.G88
import Direct300.Search

namespace Direct300.S8760
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30099289753 30102572000 101988171127 101999815078

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8760
