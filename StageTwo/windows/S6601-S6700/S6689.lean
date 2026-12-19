import Joins.G67
import Direct300.Search

namespace Direct300.S6689
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23263937637 23267258256 77873551909 77885195857

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6689
