import Joins.G80
import Direct300.Search

namespace Direct300.S7939
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27398954360 27402250506 92428488667 92440132617

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7939
