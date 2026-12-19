import Joins.G19
import Direct300.Search

namespace Direct300.S1872
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6905939926 6909454561 21781998626 21793643636

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1872
