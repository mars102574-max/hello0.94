import Joins.G45
import Direct300.Search

namespace Direct300.S4487
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15892198111 15895577169 52233575320 52245219266

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4487
