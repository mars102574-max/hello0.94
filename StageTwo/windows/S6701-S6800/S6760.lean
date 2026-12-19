import Joins.G68
import Direct300.Search

namespace Direct300.S6760
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23499648345 23502967445 78700272317 78711916265

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6760
