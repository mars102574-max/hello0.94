import Joins.G92
import Direct300.Search

namespace Direct300.S9109
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31243832432 31247109192 106051909472 106063553420

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9109
