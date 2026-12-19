import Joins.G89
import Direct300.Search

namespace Direct300.S8877
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30483204145 30486484526 103350513210 103362157159

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8877
