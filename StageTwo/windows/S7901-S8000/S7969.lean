import Joins.G80
import Direct300.Search

namespace Direct300.S7969
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27497830963 27501126574 92777807149 92789451100

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7969
