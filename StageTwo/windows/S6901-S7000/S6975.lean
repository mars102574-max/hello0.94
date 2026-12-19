import Joins.G70
import Direct300.Search

namespace Direct300.S6975
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24212771267 24216085872 81203721442 81215365390

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6975
