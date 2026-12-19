import Joins.G79
import Direct300.Search

namespace Direct300.S7873
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27181369144 27184666473 91659988007 91671631953

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7873
