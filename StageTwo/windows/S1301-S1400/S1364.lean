import Joins.G14
import Direct300.Search

namespace Direct300.S1364
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5108116144 5111682421 15866333835 15877978847

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1364
