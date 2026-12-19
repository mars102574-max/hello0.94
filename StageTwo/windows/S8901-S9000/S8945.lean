import Joins.G90
import Direct300.Search

namespace Direct300.S8945
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30706234115 30709513425 104142301768 104153945719

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8945
