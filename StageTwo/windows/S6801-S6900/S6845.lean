import Joins.G69
import Direct300.Search

namespace Direct300.S6845
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23781696316 23785013621 79690008016 79701651965

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6845
