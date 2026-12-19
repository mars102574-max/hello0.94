import Joins.G17
import Direct300.Search

namespace Direct300.S1628
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6045670678 6049207911 18940616324 18952261334

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1628
