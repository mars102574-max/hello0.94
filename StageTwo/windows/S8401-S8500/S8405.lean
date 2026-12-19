import Joins.G85
import Direct300.Search

namespace Direct300.S8405
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28933062459 28936350534 97854569090 97866213037

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8405
