import Joins.G84
import Direct300.Search

namespace Direct300.S8306
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28607459519 28610749267 96701818100 96713462047

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8306
