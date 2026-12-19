import Joins.G83
import Direct300.Search

namespace Direct300.S8210
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28291564127 28294855519 95583998956 95595642906

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8210
