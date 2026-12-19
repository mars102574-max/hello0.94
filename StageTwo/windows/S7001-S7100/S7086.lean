import Joins.G71
import Direct300.Search

namespace Direct300.S7086
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24580567698 24583880042 82496199822 82507843774

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7086
