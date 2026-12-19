import Joins.G26
import Direct300.Search

namespace Direct300.S2506
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9118789255 9122257592 29164934603 29176579611

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2506
