import Joins.G25
import Direct300.Search

namespace Direct300.S2408
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8778584495 8782059093 28023723679 28035368686

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2408
