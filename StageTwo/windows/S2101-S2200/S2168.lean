import Joins.G22
import Direct300.Search

namespace Direct300.S2168
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7942720276 7946211459 25228921417 25240566423

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2168
