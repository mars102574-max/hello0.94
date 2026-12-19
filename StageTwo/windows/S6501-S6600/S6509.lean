import Joins.G66
import Direct300.Search

namespace Direct300.S6509
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22665872305 22669196854 75777641016 75789284966

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6509
