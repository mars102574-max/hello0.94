import Joins.G11
import Direct300.Search

namespace Direct300.S1007
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3827099949 3830713056 11711503915 11723135884

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1007
