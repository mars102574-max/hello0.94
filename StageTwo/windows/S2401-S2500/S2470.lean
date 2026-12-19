import Joins.G25
import Direct300.Search

namespace Direct300.S2470
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8993887252 8997357858 28745714265 28757359274

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2470
