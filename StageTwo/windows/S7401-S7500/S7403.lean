import Joins.G75
import Direct300.Search

namespace Direct300.S7403
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25629584394 25632890483 86187331783 86198975736

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7403
