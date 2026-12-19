import Joins.G65
import Direct300.Search

namespace Direct300.S6402
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22310016794 22313343735 74531738430 74543382379

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6402
