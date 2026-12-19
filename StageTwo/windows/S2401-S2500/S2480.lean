import Joins.G25
import Direct300.Search

namespace Direct300.S2480
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9028590456 9032060428 28862164359 28873809368

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2480
