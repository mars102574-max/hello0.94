import Joins.G08
import Direct300.Search

namespace Direct300.S0722
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2789658472 2793328920 8396392572 8408024543

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0722
