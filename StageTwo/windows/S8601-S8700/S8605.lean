import Joins.G87
import Direct300.Search

namespace Direct300.S8605
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29590346177 29593630936 100183358971 100195002919

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8605
