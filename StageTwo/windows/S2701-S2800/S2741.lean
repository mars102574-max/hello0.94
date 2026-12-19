import Joins.G28
import Direct300.Search

namespace Direct300.S2741
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9932185174 9935639523 31901511820 31913156829

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2741
