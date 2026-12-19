import Joins.G05
import Direct300.Search

namespace Direct300.S0482
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1900703239 1904445741 5604719864 5616351832

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0482
