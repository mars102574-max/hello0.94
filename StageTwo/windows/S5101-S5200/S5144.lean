import Joins.G52
import Direct300.Search

namespace Direct300.S5144
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18105441670 18108800504 59883650077 59895294027

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5144
