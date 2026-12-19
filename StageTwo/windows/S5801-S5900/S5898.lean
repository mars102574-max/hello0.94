import Joins.G59
import Direct300.Search

namespace Direct300.S5898
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20630282331 20633621155 68663187930 68674831878

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5898
