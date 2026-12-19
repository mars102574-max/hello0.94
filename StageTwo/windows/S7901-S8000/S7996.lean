import Joins.G80
import Direct300.Search

namespace Direct300.S7996
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27586806212 27590101344 93092193781 93103837733

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7996
