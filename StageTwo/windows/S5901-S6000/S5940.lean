import Joins.G60
import Direct300.Search

namespace Direct300.S5940
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20770491788 20773829581 69152233805 69163877755

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5940
