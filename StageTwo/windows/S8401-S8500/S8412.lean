import Joins.G85
import Direct300.Search

namespace Direct300.S8412
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28956078634 28959366592 97936076737 97947720686

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8412
