import Joins.G42
import Direct300.Search

namespace Direct300.S4180
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14853159100 14856549052 48658680386 48670325396

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4180
