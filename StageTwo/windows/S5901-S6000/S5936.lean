import Joins.G60
import Direct300.Search

namespace Direct300.S5936
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20757140371 20760478262 69105658007 69117301956

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5936
