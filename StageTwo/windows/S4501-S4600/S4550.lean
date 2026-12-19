import Joins.G46
import Direct300.Search

namespace Direct300.S4550
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16105014330 16108391314 52967144130 52978788079

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4550
