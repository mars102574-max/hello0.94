import Joins.G89
import Direct300.Search

namespace Direct300.S8851
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30397908670 30401189464 103047770523 103059414475

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8851
