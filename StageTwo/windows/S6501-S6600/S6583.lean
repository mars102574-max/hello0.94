import Joins.G66
import Direct300.Search

namespace Direct300.S6583
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22911829309 22915152228 76639293273 76650937222

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6583
