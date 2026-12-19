import Joins.G80
import Direct300.Search

namespace Direct300.S7992
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27573625511 27576920713 93045617987 93057261936

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7992
