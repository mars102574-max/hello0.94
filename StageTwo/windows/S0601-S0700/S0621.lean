import Joins.G07
import Direct300.Search

namespace Direct300.S0621
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2417625752 2421322755 7221563640 7233195612

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0621
