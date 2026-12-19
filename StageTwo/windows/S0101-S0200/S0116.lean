import Joins.G02
import Direct300.Search

namespace Direct300.S0116
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 490368423 494394953 1340242851 1351891366

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0116
