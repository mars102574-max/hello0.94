import Joins.G82
import Direct300.Search

namespace Direct300.S8198
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28252066081 28255357680 95444271563 95455915514

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8198
