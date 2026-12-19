import Joins.G81
import Direct300.Search

namespace Direct300.S8084
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27876710164 27880003745 94116861330 94128505281

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8084
