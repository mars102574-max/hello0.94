import Joins.G17
import Direct300.Search

namespace Direct300.S1610
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5981983306 5985522350 18731006156 18742651164

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1610
