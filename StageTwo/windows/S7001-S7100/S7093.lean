import Joins.G71
import Direct300.Search

namespace Direct300.S7093
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24603753677 24607065879 82577707469 82589351418

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7093
