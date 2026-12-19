import Joins.G60
import Direct300.Search

namespace Direct300.S5984
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20917331591 20920668312 69664567579 69676211529

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5984
