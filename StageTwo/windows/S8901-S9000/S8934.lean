import Joins.G90
import Direct300.Search

namespace Direct300.S8934
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30670160675 30673440157 104014218326 104025862275

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8934
