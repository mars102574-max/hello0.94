import Joins.G61
import Direct300.Search

namespace Direct300.S6003
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20980725137 20984061397 69885802618 69897446567

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6003
