import Joins.G86
import Direct300.Search

namespace Direct300.S8585
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29524647549 29527932636 99950479982 99962123931

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8585
