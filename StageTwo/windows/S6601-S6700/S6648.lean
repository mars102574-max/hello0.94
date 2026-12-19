import Joins.G67
import Direct300.Search

namespace Direct300.S6648
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23127773689 23131095193 77396149983 77407793933

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6648
