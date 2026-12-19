import Joins.G84
import Direct300.Search

namespace Direct300.S8310
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28620618411 28623908091 96748393898 96760037844

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8310
