import Joins.G30
import Direct300.Search

namespace Direct300.S2944
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10632285309 10635728587 34265448731 34277093741

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2944
