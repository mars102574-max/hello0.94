import Joins.G55
import Direct300.Search

namespace Direct300.S5440
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19098432829 19101783450 63330259101 63341903050

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5440
