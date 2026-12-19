import Joins.G80
import Direct300.Search

namespace Direct300.S7929
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27365991923 27369288247 92312049174 92323693121

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7929
