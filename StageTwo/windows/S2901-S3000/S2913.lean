import Joins.G30
import Direct300.Search

namespace Direct300.S2913
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10525517561 10528962475 33904453440 33916098449

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2913
