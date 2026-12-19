import Joins.G51
import Direct300.Search

namespace Direct300.S5029
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17718983413 17722345577 58544595895 58556239844

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5029
