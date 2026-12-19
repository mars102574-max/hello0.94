import Joins.G83
import Direct300.Search

namespace Direct300.S8250
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28423206386 28426497091 96049756931 96061400883

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8250
