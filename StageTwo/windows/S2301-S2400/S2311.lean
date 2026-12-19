import Joins.G24
import Direct300.Search

namespace Direct300.S2311
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8441233440 8444714515 26894157762 26905802773

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2311
