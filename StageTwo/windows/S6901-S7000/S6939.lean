import Joins.G70
import Direct300.Search

namespace Direct300.S6939
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24093431751 24096747099 80784539261 80796183212

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6939
