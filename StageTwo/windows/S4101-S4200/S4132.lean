import Joins.G42
import Direct300.Search

namespace Direct300.S4132
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14690399092 14693790775 48099719934 48111364944

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4132
