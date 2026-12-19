import Joins.G17
import Direct300.Search

namespace Direct300.S1686
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6250666948 6254198490 19616026870 19627671880

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1686
