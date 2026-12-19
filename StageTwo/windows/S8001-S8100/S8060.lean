import Joins.G81
import Direct300.Search

namespace Direct300.S8060
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27797658972 27800952973 93837406546 93849050493

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8060
