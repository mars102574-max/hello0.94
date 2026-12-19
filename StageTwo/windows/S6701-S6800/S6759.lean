import Joins.G68
import Direct300.Search

namespace Direct300.S6759
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23496329223 23499648345 78688628368 78700272317

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6759
