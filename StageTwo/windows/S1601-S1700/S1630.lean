import Joins.G17
import Direct300.Search

namespace Direct300.S1630
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6052745044 6056282078 18963906342 18975551355

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1630
