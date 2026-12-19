import Joins.G44
import Direct300.Search

namespace Direct300.S4381
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15533828091 15537210713 50999316681 51010960631

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4381
