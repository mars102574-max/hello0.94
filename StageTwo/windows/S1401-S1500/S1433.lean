import Joins.G15
import Direct300.Search

namespace Direct300.S1433
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5353909672 5357467801 16669839486 16681484497

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1433
