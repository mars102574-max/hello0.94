import Joins.G01
import Direct300.Search

namespace Direct300.S0067
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 290945533 295021328 771020874 782475150

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0067
