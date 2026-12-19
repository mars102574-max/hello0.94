import Joins.G59
import Direct300.Search

namespace Direct300.S5863
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20513407901 20516747591 68255649702 68267293648

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5863
