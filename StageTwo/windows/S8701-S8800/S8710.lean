import Joins.G88
import Direct300.Search

namespace Direct300.S8710
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29935156917 29938439969 101405973657 101417617607

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8710
