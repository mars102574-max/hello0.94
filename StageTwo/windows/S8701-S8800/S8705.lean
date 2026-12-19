import Joins.G88
import Direct300.Search

namespace Direct300.S8705
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29918741416 29922024549 101347753910 101359397861

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8705
