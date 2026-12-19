import Joins.G52
import Direct300.Search

namespace Direct300.S5103
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17967704781 17971064792 59406248153 59417892100

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5103
