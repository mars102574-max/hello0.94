import Joins.G29
import Direct300.Search

namespace Direct300.S2898
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10473837469 10477283181 33729778299 33741423306

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2898
