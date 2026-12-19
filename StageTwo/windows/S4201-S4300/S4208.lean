import Joins.G43
import Direct300.Search

namespace Direct300.S4208
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14948064231 14951453182 48984740651 48996385658

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4208
