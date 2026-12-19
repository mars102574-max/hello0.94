import Joins.G21
import Direct300.Search

namespace Direct300.S2049
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7526735982 7530236147 23843165295 23854810304

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2049
