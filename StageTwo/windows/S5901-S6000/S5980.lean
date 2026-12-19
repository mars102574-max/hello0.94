import Joins.G60
import Direct300.Search

namespace Direct300.S5980
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20903984466 20907321283 69617991782 69629635728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5980
