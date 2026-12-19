import Joins.G02
import Direct300.Search

namespace Direct300.S0191
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 788229910 792154313 2213881369 2225529880

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0191
