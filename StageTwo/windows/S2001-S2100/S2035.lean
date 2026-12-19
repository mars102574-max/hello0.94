import Joins.G21
import Direct300.Search

namespace Direct300.S2035
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7477725468 7481226727 23680135163 23691780170

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2035
