import Joins.G07
import Direct300.Search

namespace Direct300.S0641
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2491512123 2495203509 7454203032 7465835001

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0641
