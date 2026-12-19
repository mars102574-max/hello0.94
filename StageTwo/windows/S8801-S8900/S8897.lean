import Joins.G89
import Direct300.Search

namespace Direct300.S8897
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30548808765 30552088831 103583392196 103595036148

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8897
