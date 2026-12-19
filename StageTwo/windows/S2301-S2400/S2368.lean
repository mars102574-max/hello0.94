import Joins.G24
import Direct300.Search

namespace Direct300.S2368
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8639546687 8643023921 27557923303 27569568312

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2368
