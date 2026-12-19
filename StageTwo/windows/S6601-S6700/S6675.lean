import Joins.G67
import Direct300.Search

namespace Direct300.S6675
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23217446709 23220767629 77710536619 77722180566

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6675
