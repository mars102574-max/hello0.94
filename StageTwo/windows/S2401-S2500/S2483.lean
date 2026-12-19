import Joins.G25
import Direct300.Search

namespace Direct300.S2483
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9039000182 9042469965 28897099385 28908744396

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2483
