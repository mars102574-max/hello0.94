import Joins.G49
import Direct300.Search

namespace Direct300.S4806
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16968476612 16971845475 55947995179 55959639126

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4806
