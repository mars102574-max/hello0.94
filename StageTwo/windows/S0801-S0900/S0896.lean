import Joins.G09
import Direct300.Search

namespace Direct300.S0896
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3424952484 3428585521 10420355286 10431987257

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0896
