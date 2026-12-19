import Joins.G80
import Direct300.Search

namespace Direct300.S7968
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27494535335 27497830963 92766163200 92777807149

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7968
