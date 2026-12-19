import Joins.G62
import Direct300.Search

namespace Direct300.S6148
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21464232490 21467565288 71574175281 71585819231

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6148
