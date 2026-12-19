import Joins.G71
import Direct300.Search

namespace Direct300.S7087
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24583880042 24587192365 82507843774 82519487723

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7087
