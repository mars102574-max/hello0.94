import Joins.G93
import Direct300.Search

namespace Direct300.S9261
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31741724437 31744998879 107821789781 107833433730

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9261
