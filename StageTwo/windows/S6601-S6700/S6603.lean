import Joins.G67
import Direct300.Search

namespace Direct300.S6603
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22978283538 22981606020 76872172261 76883816210

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6603
