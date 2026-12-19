import Joins.G57
import Direct300.Search

namespace Direct300.S5652
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19808170759 19811515790 65798776377 65810420323

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5652
