import Joins.G73
import Direct300.Search

namespace Direct300.S7239
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25087123059 25090432347 84277724081 84289368034

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7239
