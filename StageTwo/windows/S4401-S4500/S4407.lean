import Joins.G45
import Direct300.Search

namespace Direct300.S4407
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15621765209 15625146948 51302059364 51313703313

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4407
