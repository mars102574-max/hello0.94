import Joins.G88
import Direct300.Search

namespace Direct300.S8702
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29908891922 29912175103 101312822064 101324466014

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8702
