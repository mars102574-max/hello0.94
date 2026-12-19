import Joins.G60
import Direct300.Search

namespace Direct300.S5918
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20697054144 20700392476 68896066918 68907710867

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5918
