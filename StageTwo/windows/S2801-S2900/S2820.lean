import Joins.G29
import Direct300.Search

namespace Direct300.S2820
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10204905812 10208355750 32821467563 32833112573

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2820
