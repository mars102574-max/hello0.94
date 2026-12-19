import Joins.G83
import Direct300.Search

namespace Direct300.S8269
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28485726845 28489017225 96270991968 96282635921

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8269
