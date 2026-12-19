import Joins.G78
import Direct300.Search

namespace Direct300.S7788
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26901029963 26904328834 90670252306 90681896255

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7788
