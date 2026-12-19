import Joins.G52
import Direct300.Search

namespace Direct300.S5164
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18172612920 18175971183 60116529065 60128173014

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5164
