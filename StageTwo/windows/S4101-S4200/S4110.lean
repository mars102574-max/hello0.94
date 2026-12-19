import Joins.G42
import Direct300.Search

namespace Direct300.S4110
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14615772867 14619165351 47843529725 47855174735

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4110
