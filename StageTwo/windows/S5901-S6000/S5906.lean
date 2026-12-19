import Joins.G60
import Direct300.Search

namespace Direct300.S5906
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20656992238 20660330865 68756339527 68767983474

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5906
