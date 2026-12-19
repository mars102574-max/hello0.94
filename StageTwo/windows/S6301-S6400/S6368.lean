import Joins.G64
import Direct300.Search

namespace Direct300.S6368
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22196887353 22200215063 74135844150 74147488099

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6368
