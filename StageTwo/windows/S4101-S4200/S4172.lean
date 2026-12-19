import Joins.G42
import Direct300.Search

namespace Direct300.S4172
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14826038195 14829428434 48565520308 48577165319

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4172
