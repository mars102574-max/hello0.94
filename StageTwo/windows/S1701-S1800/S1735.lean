import Joins.G18
import Direct300.Search

namespace Direct300.S1735
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6423600440 6427127338 20186632332 20198277344

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1735
