import Joins.G79
import Direct300.Search

namespace Direct300.S7866
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27158287330 27161584786 91578480359 91590124309

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7866
