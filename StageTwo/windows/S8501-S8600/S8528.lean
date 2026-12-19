import Joins.G86
import Direct300.Search

namespace Direct300.S8528
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29337370386 29340656412 99286774867 99298418816

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8528
