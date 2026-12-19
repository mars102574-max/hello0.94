import Joins.G02
import Direct300.Search

namespace Direct300.S0192
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 792154313 796077675 2225529880 2237178395

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0192
