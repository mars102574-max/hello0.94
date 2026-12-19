import Joins.G28
import Direct300.Search

namespace Direct300.S2732
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9901093477 9904548337 31796706733 31808351741

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2732
