import Joins.G45
import Direct300.Search

namespace Direct300.S4412
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15638673567 15642055137 51360279114 51371923063

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4412
