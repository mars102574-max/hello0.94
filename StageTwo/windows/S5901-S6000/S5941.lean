import Joins.G60
import Direct300.Search

namespace Direct300.S5941
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20773829581 20777167349 69163877755 69175521703

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5941
