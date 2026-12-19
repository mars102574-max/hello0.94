import Joins.G75
import Direct300.Search

namespace Direct300.S7483
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25894010801 25897315357 87118847738 87130491689

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7483
