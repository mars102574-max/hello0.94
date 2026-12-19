import Joins.G07
import Direct300.Search

namespace Direct300.S0623
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2425019472 2428715904 7244827580 7256459550

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0623
