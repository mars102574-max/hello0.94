import Joins.G70
import Direct300.Search

namespace Direct300.S6991
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24265802490 24269116767 81390024629 81401668578

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6991
