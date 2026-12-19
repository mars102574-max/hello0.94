import Joins.G19
import Direct300.Search

namespace Direct300.S1811
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6691382806 6694902775 21071653051 21083298059

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1811
