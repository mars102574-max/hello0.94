import Joins.G42
import Direct300.Search

namespace Direct300.S4129
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14680223825 14683615617 48064784905 48076429914

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4129
