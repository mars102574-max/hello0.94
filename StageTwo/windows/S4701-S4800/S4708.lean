import Joins.G48
import Direct300.Search

namespace Direct300.S4708
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16638177461 16641549377 54806888135 54818532086

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4708
