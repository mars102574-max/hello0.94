import Joins.G67
import Direct300.Search

namespace Direct300.S6616
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23021474105 23024796304 77023543602 77035187553

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6616
