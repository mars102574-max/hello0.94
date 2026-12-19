import Joins.G07
import Direct300.Search

namespace Direct300.S0650
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2524724708 2528413628 7558890761 7570522728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0650
