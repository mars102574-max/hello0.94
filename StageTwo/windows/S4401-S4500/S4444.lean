import Joins.G45
import Direct300.Search

namespace Direct300.S4444
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15746867089 15750247582 51732885493 51744529443

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4444
