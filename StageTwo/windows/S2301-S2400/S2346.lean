import Joins.G24
import Direct300.Search

namespace Direct300.S2346
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8563030654 8566509358 27301733095 27313378103

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2346
