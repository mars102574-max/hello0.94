import Joins.G19
import Direct300.Search

namespace Direct300.S1810
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6687862747 6691382806 21060008041 21071653051

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1810
