import Joins.G74
import Direct300.Search

namespace Direct300.S7318
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25348496157 25351803893 85197596087 85209240034

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7318
