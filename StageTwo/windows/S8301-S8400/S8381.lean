import Joins.G84
import Direct300.Search

namespace Direct300.S8381
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28854143608 28857432087 97575114305 97586758254

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8381
