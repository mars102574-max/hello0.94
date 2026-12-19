import Joins.G45
import Direct300.Search

namespace Direct300.S4415
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15648818175 15652199644 51395210959 51406854910

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4415
