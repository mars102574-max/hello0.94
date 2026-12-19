import Joins.G84
import Direct300.Search

namespace Direct300.S8343
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28729168903 28732458024 97132644224 97144288175

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8343
