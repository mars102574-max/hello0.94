import Joins.G06
import Direct300.Search

namespace Direct300.S0577
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2254667060 2258377148 6709756979 6721388948

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0577
