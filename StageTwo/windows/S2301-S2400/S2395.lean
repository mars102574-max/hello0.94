import Joins.G24
import Direct300.Search

namespace Direct300.S2395
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8733408762 8736884211 27872338558 27883983564

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2395
