import Joins.G71
import Direct300.Search

namespace Direct300.S7072
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24534192769 24537505396 82333184531 82344828482

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7072
