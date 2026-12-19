import Joins.G81
import Direct300.Search

namespace Direct300.S8051
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27768012166 27771306326 93732610999 93744254949

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8051
