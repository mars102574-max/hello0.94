import Joins.G67
import Direct300.Search

namespace Direct300.S6658
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23160987756 23164309043 77512589479 77524233426

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6658
