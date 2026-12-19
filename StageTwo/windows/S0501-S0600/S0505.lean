import Joins.G06
import Direct300.Search

namespace Direct300.S0505
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1986687006 1990421057 5872255167 5883887136

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0505
