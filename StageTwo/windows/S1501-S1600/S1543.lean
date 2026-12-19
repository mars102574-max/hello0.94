import Joins.G16
import Direct300.Search

namespace Direct300.S1543
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5744633097 5748179083 17950790524 17962435532

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1543
