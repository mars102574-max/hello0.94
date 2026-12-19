import Joins.G27
import Direct300.Search

namespace Direct300.S2688
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9749022943 9752480330 31284326320 31295971329

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2688
