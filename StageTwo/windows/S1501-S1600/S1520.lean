import Joins.G16
import Direct300.Search

namespace Direct300.S1520
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5663045979 5666594425 17682955307 17694600318

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1520
