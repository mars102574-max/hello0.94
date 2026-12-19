import Joins.G42
import Direct300.Search

namespace Direct300.S4133
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14693790775 14697182421 48111364944 48123009951

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4133
