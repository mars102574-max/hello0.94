import Joins.G41
import Direct300.Search

namespace Direct300.S4022
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14317090217 14320485952 46818768894 46830413907

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4022
