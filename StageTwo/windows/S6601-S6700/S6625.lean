import Joins.G67
import Direct300.Search

namespace Direct300.S6625
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23051373111 23054695114 77128339146 77139983096

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6625
