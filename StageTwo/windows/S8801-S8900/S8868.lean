import Joins.G89
import Direct300.Search

namespace Direct300.S8868
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30453680001 30456960525 103245717666 103257361615

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8868
