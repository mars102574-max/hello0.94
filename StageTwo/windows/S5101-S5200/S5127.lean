import Joins.G52
import Direct300.Search

namespace Direct300.S5127
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18048337112 18051696433 59685702936 59697346886

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5127
