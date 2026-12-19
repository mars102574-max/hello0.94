import Joins.G90
import Direct300.Search

namespace Direct300.S8968
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30781654265 30784933214 104410112605 104421756555

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8968
