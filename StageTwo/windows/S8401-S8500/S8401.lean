import Joins.G85
import Direct300.Search

namespace Direct300.S8401
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28919909990 28923198132 97807993293 97819637240

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8401
