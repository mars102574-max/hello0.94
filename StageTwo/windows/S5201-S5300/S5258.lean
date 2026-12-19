import Joins.G53
import Direct300.Search

namespace Direct300.S5258
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18488165944 18491521555 61211060310 61222704258

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5258
