import Joins.G28
import Direct300.Search

namespace Direct300.S2800
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10135895478 10139346520 32588567374 32600212384

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2800
