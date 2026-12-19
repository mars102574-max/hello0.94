import Joins.G07
import Direct300.Search

namespace Direct300.S0698
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2701494109 2705170482 8117225300 8128857272

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0698
