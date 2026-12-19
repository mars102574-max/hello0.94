import Joins.G42
import Direct300.Search

namespace Direct300.S4164
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14798914992 14802305518 48472360236 48484005243

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4164
