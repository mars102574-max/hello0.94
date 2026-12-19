import Joins.G24
import Direct300.Search

namespace Direct300.S2387
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8705602796 8709078772 27779178480 27790823490

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2387
