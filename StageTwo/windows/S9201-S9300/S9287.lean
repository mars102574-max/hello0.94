import Joins.G93
import Direct300.Search

namespace Direct300.S9287
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31826855017 31830129067 108124532464 108136176416

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9287
