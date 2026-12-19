import Joins.G84
import Direct300.Search

namespace Direct300.S8309
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28617328713 28620618411 96736749946 96748393898

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8309
