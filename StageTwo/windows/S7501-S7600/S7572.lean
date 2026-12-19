import Joins.G76
import Direct300.Search

namespace Direct300.S7572
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26188041982 26191344853 88155159235 88166803183

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7572
