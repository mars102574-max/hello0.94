import Joins.G18
import Direct300.Search

namespace Direct300.S1799
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6649136206 6652657248 20931912938 20943557947

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1799
