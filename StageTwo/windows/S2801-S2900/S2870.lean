import Joins.G29
import Direct300.Search

namespace Direct300.S2870
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10377335773 10380782988 33403718034 33415363045

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2870
