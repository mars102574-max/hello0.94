import Joins.G04
import Direct300.Search

namespace Direct300.S0350
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1402513402 1406324251 4067828447 4079488715

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0350
