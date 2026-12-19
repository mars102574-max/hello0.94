import Joins.G80
import Direct300.Search

namespace Direct300.S8000
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27599986631 27603281691 93138769582 93150413530

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8000
