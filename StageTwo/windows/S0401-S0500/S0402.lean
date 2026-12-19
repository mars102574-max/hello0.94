import Joins.G05
import Direct300.Search

namespace Direct300.S0402
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1600000000 1603775763 4674162293 4685794265

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0402
