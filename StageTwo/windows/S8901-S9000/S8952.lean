import Joins.G90
import Direct300.Search

namespace Direct300.S8952
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30729188952 30732468152 104223809415 104235453366

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8952
