import Joins.G90
import Direct300.Search

namespace Direct300.S8941
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30693116720 30696396093 104095725969 104107369921

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8941
