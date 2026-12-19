import Joins.G87
import Direct300.Search

namespace Direct300.S8604
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29587061401 29590346177 100171715021 100183358971

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8604
