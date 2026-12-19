import Joins.G11
import Direct300.Search

namespace Direct300.S1010
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3837938766 3841551368 11746399823 11758031792

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1010
