import Joins.G64
import Direct300.Search

namespace Direct300.S6339
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22100373871 22103702241 73798169616 73809813566

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6339
