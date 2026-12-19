import Joins.G69
import Direct300.Search

namespace Direct300.S6883
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23907739194 23911055704 80132478094 80144122043

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6883
