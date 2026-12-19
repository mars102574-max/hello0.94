import Joins.G09
import Direct300.Search

namespace Direct300.S0824
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3162855203 3166502666 9582853474 9594485445

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0824
