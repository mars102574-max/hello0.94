import Joins.G52
import Direct300.Search

namespace Direct300.S5122
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18031540076 18034899541 59627483189 59639127139

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5122
