import Joins.G57
import Direct300.Search

namespace Direct300.S5690
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19935263859 19938607914 66241246452 66252890404

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5690
