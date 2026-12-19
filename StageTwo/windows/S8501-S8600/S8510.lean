import Joins.G86
import Direct300.Search

namespace Direct300.S8510
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29278219089 29281505413 99077183778 99088827728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8510
