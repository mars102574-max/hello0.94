import Joins.G60
import Direct300.Search

namespace Direct300.S5909
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20667008046 20670346600 68791271373 68802915323

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5909
