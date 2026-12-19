import Joins.G67
import Direct300.Search

namespace Direct300.S6680
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23234051096 23237371909 77768756363 77780400313

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6680
