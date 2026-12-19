import Joins.G58
import Direct300.Search

namespace Direct300.S5732
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20075692116 20079035098 66730292326 66741936278

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5732
