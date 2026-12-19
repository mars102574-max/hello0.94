import Joins.G53
import Direct300.Search

namespace Direct300.S5257
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18484810304 18488165944 61199416360 61211060310

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5257
