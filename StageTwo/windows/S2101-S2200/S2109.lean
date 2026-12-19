import Joins.G22
import Direct300.Search

namespace Direct300.S2109
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7736609563 7740105131 24541865859 24553510869

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2109
