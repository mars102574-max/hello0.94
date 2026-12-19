import Joins.G45
import Direct300.Search

namespace Direct300.S4482
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15875302319 15878681544 52175355570 52186999520

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4482
