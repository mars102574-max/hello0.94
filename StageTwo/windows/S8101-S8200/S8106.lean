import Joins.G82
import Direct300.Search

namespace Direct300.S8106
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27949164892 27952458088 94373028217 94384672168

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8106
