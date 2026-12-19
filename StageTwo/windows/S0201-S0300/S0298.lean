import Joins.G03
import Direct300.Search

namespace Direct300.S0298
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1203563844 1207405212 3461494603 3473154869

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0298
