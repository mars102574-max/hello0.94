import Joins.G54
import Direct300.Search

namespace Direct300.S5338
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18756527084 18759880480 62142576261 62154220213

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5338
