import Joins.G45
import Direct300.Search

namespace Direct300.S4490
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15902335187 15905714146 52268507166 52280151115

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4490
