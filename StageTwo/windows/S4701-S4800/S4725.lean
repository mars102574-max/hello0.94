import Joins.G48
import Direct300.Search

namespace Direct300.S4725
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16695495748 16698867129 55004835276 55016479225

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4725
